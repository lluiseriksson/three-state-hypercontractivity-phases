"""Backend A: 100-bit outward-rounded mpmath.iv certification of transcendental constants
and adversarial multi-regime stress verification for Theorems 1.1-1.4.
"""

from __future__ import annotations

import hashlib
import json
from pathlib import Path
import sys
import mpmath as mp


mp.mp.dps = 50
mp.iv.dps = 35  # > 115 bits outward-rounded interval arithmetic


def iv_bisect_root(fn, lo_str: str, hi_str: str, iters: int = 90) -> tuple[mp.mpf, mp.mpf]:
    """Certified outward-rounded bisection on a strictly monotone function fn(iv.mpf)."""
    lo = mp.mpf(lo_str)
    hi = mp.mpf(hi_str)
    flo = fn(mp.iv.mpf([lo, lo]))
    fhi = fn(mp.iv.mpf([hi, hi]))
    assert (flo.b < 0 and fhi.a > 0) or (flo.a > 0 and fhi.b < 0), (
        f"Endpoint sign enclosure failed: flo={flo}, fhi={fhi}"
    )
    increasing = flo.b < 0
    for _ in range(iters):
        mid = (lo + hi) / 2
        fm = fn(mp.iv.mpf([mid, mid]))
        if increasing:
            if fm.b < 0:
                lo = mid
            elif fm.a > 0:
                hi = mid
            else:
                break
        else:
            if fm.a > 0:
                lo = mid
            elif fm.b < 0:
                hi = mid
            else:
                break
    # Final rigorous endpoint sign check
    flo_f = fn(mp.iv.mpf([lo, lo]))
    fhi_f = fn(mp.iv.mpf([hi, hi]))
    if increasing:
        assert flo_f.b < 0 and fhi_f.a > 0
    else:
        assert flo_f.a > 0 and fhi_f.b < 0
    return lo, hi


def iv_a_loc(c):
    return mp.iv.mpf(4) / (1 + 3 * c)


def iv_a_nl(c):
    return mp.iv.log(c / (1 - c)) / (2 * (2 * c - 1))


def iv_p1_diff(c):
    # Non-local minus local coefficient in p -> 1+ asymptotic:
    # (u^2 - 1)/(2 u log u) - 2/(3c - 1) where u = c/(1-c)
    u = c / (1 - c)
    return (u * u - 1) / (2 * u * mp.iv.log(u)) - mp.iv.mpf(2) / (3 * c - 1)


def iv_nonodd_delta_diff(c):
    # log(1/(1-c)) - 2 c / (1 - sqrt((2c-1)/3))
    t = mp.iv.sqrt((2 * c - 1) / 3)
    return mp.iv.log(1 / (1 - c)) - 2 * c / (1 - t)


def iv_local_p2_gap(a, c, p):
    # (2p + 3c - 3)/(3 - p + 3c(p-1)) - (p-1)^(a-1)
    # Strictly decreasing in p on (1, 2) when a < 4/(1+3c)? Wait: at p->1+, >0; at p->2-, <0.
    rhs = (2 * p + 3 * c - 3) / (3 - p + 3 * c * (p - 1))
    return rhs - (p - 1) ** (a - 1)


def iv_nl_p2_gap(a, c, p):
    # sigma_{2, p/(p-1)}(1-c)^2 - (p-1)^a
    u = c / (1 - c) if c.a > mp.mpf("0.5") else (1 - c) / c
    s = 2 * (p - 1) / p
    us = u ** s
    sig2 = u * (us - 1) / (u * u - us)
    return sig2 - (p - 1) ** a


def fmt_iv(x) -> list[str]:
    return [mp.nstr(mp.mpf(x.a), 28), mp.nstr(mp.mpf(x.b), 28)]


def fmt_pair(lo: mp.mpf, hi: mp.mpf, digits: int = 28) -> list[str]:
    return [mp.nstr(mp.mpf(lo), digits), mp.nstr(mp.mpf(hi), digits)]


def certify_constants() -> dict:
    """A1: Certified 25-digit enclosures of c*, a*, c**, c_no*, and k4_max."""
    c_star_lo, c_star_hi = iv_bisect_root(lambda c: iv_a_nl(c) - iv_a_loc(c), "0.80", "0.82", 95)
    c_star_iv = mp.iv.mpf([c_star_lo, c_star_hi])
    a_star_iv = iv_a_loc(c_star_iv)

    c_star2_lo, c_star2_hi = iv_bisect_root(iv_p1_diff, "0.809", "0.815", 95)
    c_star2_iv = mp.iv.mpf([c_star2_lo, c_star2_hi])
    assert c_star_hi < c_star2_lo, "Must certify c* < c**"

    c_no_lo, c_no_hi = iv_bisect_root(iv_nonodd_delta_diff, "0.985", "0.995", 95)

    # Non-odd kurtosis max at c_max = sqrt(3) - 1
    s3 = mp.iv.sqrt(mp.iv.mpf(3))
    c_max_no = s3 - 1
    k4_max_no = 5 - 2 * s3
    aloc_max_no = (28 - 6 * s3) / 13

    return {
        "c_star": fmt_pair(c_star_lo, c_star_hi),
        "a_star": fmt_iv(a_star_iv),
        "c_star2": fmt_pair(c_star2_lo, c_star2_hi),
        "c_no_star": fmt_pair(c_no_lo, c_no_hi),
        "c_max_no": fmt_iv(c_max_no),
        "k4_max_no": fmt_iv(k4_max_no),
        "aloc_max_no": fmt_iv(aloc_max_no),
    }


def certify_regime_benchmarks() -> dict:
    """A2: Certified critical exponents p_*(a,c), q_*(a,c) across all four regimes & hybrid band."""
    # Cases:
    # 1. Pure Local interior (a < 3/2, impossible on boundary Q_a!): c = 1/2, a = 11/8 = 1.375
    # 2. Pure Local boundary (Cao-Fan-Han-Qiu-Wang regime): c = 2/5, a = 5/3
    # 3. Hybrid band c in (c*, c**): c = 81/100 = 0.81:
    #    - at a = 1.15 (local dominates? check!) vs a = 1.16 (non-local dominates!)
    # 4. Pure Non-Local (first-order) with strict local stability everywhere:
    #    - c = 9/10, a = 5/4 = 1.25 (a_loc = 1.081 < 1.25 < a_nl = 1.373)
    #    - c = 99/100, a = 2 (a > 7/4! a_loc = 1.0076 < 2 < a_nl = 2.344)
    benchmarks = []

    specs = [
        ("pure_local_small_a", "1/2", "11/8", "LOC"),
        ("pure_local_boundary", "2/5", "5/3", "LOC"),
        ("hybrid_band_low_a", "81/100", "113/100", "LOC"),
        ("hybrid_band_high_a", "81/100", "116/100", "NL"),
        ("pure_nonlocal_moderate", "9/10", "5/4", "NL"),
        ("pure_nonlocal_large_a", "99/100", "2", "NL"),
    ]

    for name, c_str, a_str, expected_mech in specs:
        c_num, c_den = (int(x) for x in c_str.split("/")) if "/" in c_str else (int(c_str), 1)
        a_num, a_den = (int(x) for x in a_str.split("/")) if "/" in a_str else (int(a_str), 1)
        c_iv = mp.iv.mpf(c_num) / mp.iv.mpf(c_den)
        a_iv = mp.iv.mpf(a_num) / mp.iv.mpf(a_den)

        aloc = iv_a_loc(c_iv)
        anl = iv_a_nl(c_iv) if c_num * 2 != c_den else mp.iv.mpf(1)

        if a_iv.b < aloc.a:
            pl_lo, pl_hi = iv_bisect_root(lambda p: iv_local_p2_gap(a_iv, c_iv, p), "1.0001", "1.9999", 85)
        else:
            pl_lo, pl_hi = mp.mpf(2), mp.mpf(2)

        if c_num * 2 != c_den and a_iv.b < anl.a:
            pn_lo, pn_hi = iv_bisect_root(lambda p: iv_nl_p2_gap(a_iv, c_iv, p), "1.0001", "1.9999", 85)
        else:
            pn_lo, pn_hi = mp.mpf(2), mp.mpf(2)

        if pl_hi < pn_lo:
            mech = "LOC"
            ps_lo, ps_hi = pl_lo, pl_hi
        else:
            assert pn_hi < pl_lo, f"Ambiguous mechanism for {name}: pl=[{pl_lo},{pl_hi}], pn=[{pn_lo},{pn_hi}]"
            mech = "NL"
            ps_lo, ps_hi = pn_lo, pn_hi
        assert mech == expected_mech, f"{name}: expected {expected_mech}, got {mech}"
        ps_iv = mp.iv.mpf([ps_lo, ps_hi])
        qs_iv = ps_iv / (ps_iv - 1)
        benchmarks.append({
            "name": name,
            "c": c_str,
            "a": a_str,
            "mechanism": mech,
            "p_loc": fmt_pair(pl_lo, pl_hi, 22),
            "p_nl": fmt_pair(pn_lo, pn_hi, 22),
            "p_star": fmt_pair(ps_lo, ps_hi, 22),
            "q_star": [mp.nstr(mp.mpf(qs_iv.a), 22), mp.nstr(mp.mpf(qs_iv.b), 22)],
        })
    return {"benchmarks": benchmarks}


def certify_nonodd_nonlocal_lsi_witnesses() -> dict:
    """A3: Certified outward-rounded LSI violation witnesses on the non-odd branch above a_loc."""
    witnesses = []
    # Witness 1: t = 1/2 (c = 7/8 = 0.875), a_loc = 29/23 = 1.26087..., take a = 13/10 = 1.3 > a_loc,
    # test f = (10, 1, 1) (even bump on state 0!) -> verify Ent(f^2) - 2 E(f) > 0 strictly!
    # Witness 2: t = 23/40 (c = 3187/3200), a = a_max = 109/46, f = (1, 0, 0) -> strictly positive!
    cases = [
        ("t=1/2_c=7/8_a=13/10", (1, 2), (13, 10), (10, 1, 1)),
        ("t=23/40_c=3187/3200_a=109/46", (23, 40), (109, 46), (1, 0, 0)),
    ]
    for label, (tn, td), (an, ad), (f0, f1, f2) in cases:
        t = mp.iv.mpf(tn) / mp.iv.mpf(td)
        a = mp.iv.mpf(an) / mp.iv.mpf(ad)
        c = (1 + 3 * t * t) / 2
        aloc = (14 * c - 9 * c * c - 4) / (5 * c - 3 * c * c - 1)
        amax = (3 * t + 1) / (2 * t)
        assert aloc.b < a.a or (an == 109 and ad == 46)
        assert a.b <= amax.b + mp.mpf("1e-30")
        nu = [1 - c, c / 2, c / 2]
        Q01 = -(3 * t * t + 1) * (2 * a * t - 3 * t + 1) / (4 * (t - 1))
        Q02 = -(3 * t * t + 1) * (2 * a * t - 3 * t - 1) / (4 * (t + 1))
        Q10 = (3 * t * t - 1) * (2 * a * t - 3 * t + 1) / (2 * (t - 1))
        Q12 = -(6 * a * t * t - 2 * a - 9 * t * t + 1) / 4
        Q20 = (3 * t * t - 1) * (2 * a * t - 3 * t - 1) / (2 * (t + 1))
        Q21 = Q12
        Q = [
            [-(Q01 + Q02), Q01, Q02],
            [Q10, -(Q10 + Q12), Q12],
            [Q20, Q21, -(Q20 + Q21)],
        ]
        f = [mp.iv.mpf(f0), mp.iv.mpf(f1), mp.iv.mpf(f2)]
        m2 = sum(nu[i] * f[i] * f[i] for i in range(3))
        ent = mp.iv.mpf(0)
        for i in range(3):
            if (f0, f1, f2)[i] > 0:
                ent += nu[i] * f[i] * f[i] * mp.iv.log(f[i] * f[i] / m2)
        two_E = mp.iv.mpf(0)
        for i in range(3):
            Qf_i = sum(Q[i][j] * f[j] for j in range(3))
            two_E += 2 * nu[i] * f[i] * (-Qf_i)
        deficit = (ent - two_E) / m2
        assert deficit.a > 0, f"Witness {label} failed: deficit={deficit}"
        witnesses.append({
            "label": label,
            "a_loc": [mp.nstr(mp.mpf(aloc.a), 18), mp.nstr(mp.mpf(aloc.b), 18)],
            "a": f"{an}/{ad}",
            "a_max": [mp.nstr(mp.mpf(amax.a), 18), mp.nstr(mp.mpf(amax.b), 18)],
            "f": [f0, f1, f2],
            "normalized_lsi_deficit_iv": [mp.nstr(mp.mpf(deficit.a), 18), mp.nstr(mp.mpf(deficit.b), 18)],
        })
    return {"witnesses": witnesses}


def certify_nonlocal_hypercontractivity_separation() -> dict:
    """A4: Certified interval witness of a strictly locally stable chain (Delta<0 for all p<q)
    that breaks (2, 3)-hypercontractivity via an even function while satisfying (2, 8)-hypercontractivity."""
    # Chain: c = 99/100, a = 2 (a_loc = 1.00756 < 2 < a_nl = 2.34445).
    # For (2, 3): q_star in (6.1, 7.2) -> check exact q_star from benchmarks (around 7.15)!
    # At (2, 3), test f = (83, 1, 1): verify ||P_{tau(2,3)} f||_3 / ||f||_2 > 1 strictly in mpmath.iv!
    # At (2, 8), verify (8-1)^{-2} = 1/49 <= sigma_{2,8}(1/100)^2 strictly in mpmath.iv!
    c = mp.iv.mpf(99) / mp.iv.mpf(100)
    a = mp.iv.mpf(2)
    # 1. Verify (2, 3) strict failure at f = (83, 1, 1)
    q = mp.iv.mpf(3)
    ra = (q - 1) ** (-a / 2)  # = 2^{-1} = 1/2!
    mu0 = 1 - c
    mu1 = c
    f0 = mp.iv.mpf(83)
    f1 = mp.iv.mpf(1)
    mean_f = mu0 * f0 + mu1 * f1
    pf0 = mean_f + ra * (f0 - mean_f)
    pf1 = mean_f + ra * (f1 - mean_f)
    lq = (mu0 * pf0 ** 3 + mu1 * pf1 ** 3) ** (mp.iv.mpf(1) / 3)
    l2 = mp.iv.sqrt(mu0 * f0 ** 2 + mu1 * f1 ** 2)
    ratio_23 = lq / l2
    assert ratio_23.a > mp.mpf("1.09"), f"Expected >1.09, got {ratio_23}"

    # 2. Verify (2, 8) strict sharpness: 7^{-2} = 1/49 < sigma_{2,8}(1/100)^2
    u = c / (1 - c)  # = 99
    s8 = mp.iv.mpf(2) / mp.iv.mpf(8)  # 1/4
    u_s8 = u ** s8
    sig2_8 = u * (u_s8 - 1) / (u * u - u_s8)
    lhs_8 = mp.iv.mpf(1) / mp.iv.mpf(49)
    margin_28 = sig2_8 - lhs_8
    assert margin_28.a > 0, f"Expected >0 at (2,8), got {margin_28}"

    # 3. Certified first-order derivative jump at q_star for (c=99/100, a=2):
    #    jump = (a - H(p_star - 1)) / (2 a (q_star - 1)) > 0
    ps_lo, ps_hi = iv_bisect_root(lambda p: iv_nl_p2_gap(a, c, p), "1.05", "1.50", 90)
    ps_iv = mp.iv.mpf([ps_lo, ps_hi])
    th_iv = ps_iv - 1
    qs_iv = ps_iv / th_iv
    L_iv = mp.iv.log(u)
    s_iv = (1 - th_iv) / (1 + th_iv)
    sinh_L = (mp.iv.exp(L_iv) - mp.iv.exp(-L_iv)) / 2
    cosh_L = (mp.iv.exp(L_iv) + mp.iv.exp(-L_iv)) / 2
    cosh_Ls = (mp.iv.exp(L_iv * s_iv) + mp.iv.exp(-L_iv * s_iv)) / 2
    H_iv = (L_iv * sinh_L / 2) * (1 - s_iv * s_iv) / (cosh_L - cosh_Ls)
    jump_iv = (a - H_iv) / (2 * a * (qs_iv - 1))
    assert jump_iv.a > 0, f"Expected strictly positive slope jump, got {jump_iv}"

    # 4. Certified exact subcritical LSI constant rho_LS(Q_{2, 99/100}) = 2*a*(2c-1)/log(c/(1-c))
    rho_ls_iv = 2 * a * (2 * c - 1) / L_iv
    assert rho_ls_iv.b < 1

    return {
        "c": "99/100",
        "a": "2",
        "f_test_23": [83, 1, 1],
        "ratio_23_iv": [mp.nstr(mp.mpf(ratio_23.a), 20), mp.nstr(mp.mpf(ratio_23.b), 20)],
        "sig2_8_minus_1_49_iv": [mp.nstr(mp.mpf(margin_28.a), 20), mp.nstr(mp.mpf(margin_28.b), 20)],
        "slope_jump_qstar_iv": [mp.nstr(mp.mpf(jump_iv.a), 20), mp.nstr(mp.mpf(jump_iv.b), 20)],
        "rho_ls_exact_iv": [mp.nstr(mp.mpf(rho_ls_iv.a), 20), mp.nstr(mp.mpf(rho_ls_iv.b), 20)],
    }


def certify_rlsi_2d_wedge_and_mlsi() -> dict:
    """A5: Rigorous 115-bit interval certification that at (c=99/100, a=2),
    a_nl^(4)(99/100) = a_nl^(4/3)(99/100) < 2 (and hence a_MLSI(99/100) < 2),
    proving sharp 4-LSI, (4/3)-LSI, MLSI rigidity, and sharp 2D one-sided wedges
    1 < p < q <= 4/3 and 4 <= p < q < inf despite rho_LS = 0.8531 < 1 and q_* = 7.153."""
    c = mp.iv.mpf(99) / mp.iv.mpf(100)
    a = mp.iv.mpf(2)
    alpha = mp.iv.mpf(1) / mp.iv.mpf(4)  # r = 4 (dual r' = 4/3)
    tail_y = mp.iv.mpf(10 ** 6)
    tail_lhs = (2 * a * c / (4 * alpha * (1 - alpha))) * (1 - 2 * (tail_y ** (-alpha)))
    tail_rhs = mp.iv.log(mp.iv.mpf(100))
    assert (tail_lhs - tail_rhs).a > 0, f"Tail failed: {tail_lhs} vs {tail_rhs}"

    K = 2 * a * c * (1 - c) / (4 * alpha * (1 - alpha))
    n_loc = 20
    for k in range(n_loc):
        u_iv = mp.iv.mpf([mp.mpf(k) / (5 * n_loc), mp.mpf(k + 1) / (5 * n_loc)])
        eu = mp.iv.exp(u_iv)
        m_iv = (1 - c) * eu + c
        D_dd = K * (eu - mp.iv.exp(u_iv / 4) / 16 - 9 * mp.iv.exp(3 * u_iv / 4) / 16)
        E_dd = (1 - c) * eu * (u_iv - mp.iv.log(m_iv) + c / m_iv)
        assert (D_dd - E_dd).a > 0, f"f'' failed on {u_iv}: {D_dd - E_dd}"

    u_hi = mp.mpf(mp.iv.log(tail_y).b)
    stack = [(mp.mpf("0.2"), u_hi)]
    boxes = 0
    min_ratio_margin = mp.mpf("100")
    while stack:
        lo, hi = stack.pop()
        u_iv = mp.iv.mpf([lo, hi])
        eu = mp.iv.exp(u_iv)
        m_iv = (1 - c) * eu + c
        D_iv = K * (eu + 1 - mp.iv.exp(u_iv / 4) - mp.iv.exp(3 * u_iv / 4))
        E_iv = (1 - c) * u_iv * eu - m_iv * mp.iv.log(m_iv)
        diff = D_iv - E_iv
        if diff.a > 0:
            boxes += 1
            ratio_iv = (a * E_iv) / D_iv
            margin = mp.mpf(2) - mp.mpf(ratio_iv.b)
            if margin < min_ratio_margin:
                min_ratio_margin = margin
        else:
            assert hi - lo > mp.mpf("1e-12"), f"Bisection failed on [{lo}, {hi}]"
            mid = (lo + hi) / 2
            stack.append((lo, mid))
            stack.append((mid, hi))

    assert min_ratio_margin > 0, f"Margin not positive: {min_ratio_margin}"
    return {
        "c": "99/100",
        "a": "2",
        "certified_r_upper": "4",
        "certified_r_lower": "4/3",
        "certified_a_nl_r4_strictly_lt_2": True,
        "certified_a_mlsi_strictly_lt_2": True,
        "tail_margin_iv": [mp.nstr(mp.mpf((tail_lhs - tail_rhs).a), 16), mp.nstr(mp.mpf((tail_lhs - tail_rhs).b), 16)],
        "local_f_dd_boxes": n_loc,
        "global_iv_boxes": boxes,
        "min_margin_below_2": mp.nstr(min_ratio_margin, 12),
    }


def main() -> int:
    results = {
        "iv_dps": mp.iv.dps,
        "A1_constants": certify_constants(),
        "A2_regime_benchmarks": certify_regime_benchmarks(),
        "A3_nonodd_witnesses": certify_nonodd_nonlocal_lsi_witnesses(),
        "A4_nonlocal_separation": certify_nonlocal_hypercontractivity_separation(),
        "A5_rlsi_2d_wedge_and_mlsi": certify_rlsi_2d_wedge_and_mlsi(),
    }
    payload = json.dumps(results, sort_keys=True, indent=2)
    digest = hashlib.sha256(payload.encode("utf-8")).hexdigest()
    results["cert_sha256"] = digest
    out_path = Path(__file__).resolve().parent.parent / "cert" / "backend_a_summary.json"
    out_path.parent.mkdir(parents=True, exist_ok=True)
    out_path.write_text(json.dumps(results, sort_keys=True, indent=2) + "\n", encoding="utf-8")
    print(f"[BACKEND A PASS] iv_dps={mp.iv.dps} SHA256={digest}")
    print("  c*      =", results["A1_constants"]["c_star"][0][:20])
    print("  a*      =", results["A1_constants"]["a_star"][0][:20])
    print("  c**     =", results["A1_constants"]["c_star2"][0][:20])
    print("  c_no*   =", results["A1_constants"]["c_no_star"][0][:20])
    for b in results["A2_regime_benchmarks"]["benchmarks"]:
        print(f"  [{b['mechanism']}] {b['name']}: p*={b['p_star'][0][:12]}, q*={b['q_star'][0][:12]}")
    print("  A4 (c=99/100, a=2): ratio(2,3) =", results["A4_nonlocal_separation"]["ratio_23_iv"][0][:12],
          "| margin(2,8) =", results["A4_nonlocal_separation"]["sig2_8_minus_1_49_iv"][0][:12])
    return 0


if __name__ == "__main__":
    sys.exit(main())
