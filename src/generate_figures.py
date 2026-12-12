"""Generate 3 publication-grade vector PDF figures for the Cycle #70 manuscript."""

from __future__ import annotations

import math
from pathlib import Path
import numpy as np
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
from matplotlib.patches import Polygon
from scipy.optimize import brentq

OUT_DIR = Path(__file__).resolve().parent.parent / "figures"
OUT_DIR.mkdir(parents=True, exist_ok=True)

plt.rcParams.update({
    "font.family": "serif",
    "font.size": 10,
    "axes.labelsize": 11,
    "axes.titlesize": 11.5,
    "legend.fontsize": 8.8,
    "xtick.labelsize": 9.5,
    "ytick.labelsize": 9.5,
    "axes.linewidth": 0.9,
    "pdf.fonttype": 42,
})


def a_loc(c):
    return 4.0 / (1.0 + 3.0 * c)


def a_nl(c):
    if abs(c - 0.5) < 1e-12:
        return 1.0
    return math.log(c / (1.0 - c)) / (2.0 * (2.0 * c - 1.0))


def a_loc_cp(c, p):
    rhs = (2.0 * p + 3.0 * c - 3.0) / (3.0 - p + 3.0 * c * (p - 1.0))
    return 1.0 + math.log(rhs) / math.log(p - 1.0)


def a_nl_cp(c, p):
    if abs(c - 0.5) < 1e-12:
        return 1.0
    u = max(c / (1.0 - c), (1.0 - c) / c)
    s = 2.0 * (p - 1.0) / p
    rhs = u * (u**s - 1.0) / (u * u - u**s)
    return math.log(rhs) / math.log(p - 1.0)


def make_fig1() -> None:
    c_star = brentq(lambda c: a_loc(c) - a_nl(c), 0.7, 0.9)
    a_star = a_loc(c_star)
    c_star2 = brentq(lambda c: 2.0 / (3.0 * c - 1.0) - ((c / (1 - c))**2 - 1.0) / (2.0 * (c / (1 - c)) * math.log(c / (1 - c))), 0.7, 0.9)

    fig, ax = plt.subplots(figsize=(7.6, 5.0))
    c_grid = np.linspace(0.02, 0.975, 800)
    a_max_g = 1.0 / (1.0 - c_grid)
    a_loc_g = np.array([a_loc(c) for c in c_grid])
    a_nl_g = np.array([a_nl(c) for c in c_grid])
    a_ls_g = np.maximum(a_loc_g, a_nl_g)

    y_top = 3.2

    # 1. Inadmissible region a > 1/(1-c)
    ax.fill_between(c_grid, np.minimum(a_max_g, y_top), y_top, color="#e6e6e6", hatch="///", edgecolor="#bbbbbb", linewidth=0.0, zorder=1)

    # 2. Never-sharp regime: 0 < c <= 1/3, 1 < a <= 1/(1-c)
    c_ns = np.linspace(0.02, 1.0 / 3.0, 200)
    ax.fill_between(c_ns, 1.0, 1.0 / (1.0 - c_ns), color="#f8d7da", alpha=0.85, zorder=2)

    # 3. Hypercontractively Rigid regime: c >= 3/7, max(a_loc, a_nl) <= a <= 1/(1-c)
    c_rig = np.linspace(3.0 / 7.0, 0.975, 400)
    a_ls_r = np.maximum(a_loc(c_rig), np.array([a_nl(c) for c in c_rig]))
    a_max_r = np.minimum(1.0 / (1.0 - c_rig), y_top)
    ax.fill_between(c_rig, a_ls_r, a_max_r, color="#cfe2ff", alpha=0.88, zorder=2)

    # 4. Local phase-transition regime (c in (1/3, c_star) below min(a_loc, a_max))
    c_l1 = np.linspace(1.0 / 3.0, c_star, 300)
    a_up_l1 = np.minimum(1.0 / (1.0 - c_l1), a_loc(c_l1))
    ax.fill_between(c_l1, 1.0, a_up_l1, color="#fff3cd", alpha=0.92, zorder=2)

    # 5. Non-local phase-transition regime: c in (c_star, 0.975), 1 < a < a_nl(c)
    # Split into strictly locally stable strip [a_loc, a_nl) and competing [1, a_loc)
    c_nl = np.linspace(c_star, 0.975, 300)
    a_loc_nl = a_loc(c_nl)
    a_nl_nl = np.array([a_nl(c) for c in c_nl])
    ax.fill_between(c_nl, a_loc_nl, a_nl_nl, color="#d1e7dd", alpha=0.92, zorder=2)
    ax.fill_between(c_nl, 1.0, a_loc_nl, color="#e9f5db", alpha=0.92, zorder=2)

    # Curves
    ax.plot(c_grid, a_max_g, color="#222222", lw=2.0, label=r"Boundary $Q_a$: $a = \frac{1}{1-c}$ (CFHQW 2026)", zorder=5)
    c_loc_plot = np.linspace(3.0 / 7.0, 0.975, 400)
    ax.plot(c_loc_plot, a_loc(c_loc_plot), color="#b02a37", lw=2.0, ls="-", label=r"Local LSI curve $a_{\mathrm{loc}}(c) = \frac{4}{1+3c}$", zorder=6)
    c_nl_plot = np.linspace(0.5, 0.975, 400)
    ax.plot(c_nl_plot, [a_nl(c) for c in c_nl_plot], color="#0f5132", lw=2.0, ls="--", label=r"Non-local even curve $a_{\mathrm{nl}}(c) = \frac{\log(c/(1-c))}{2(2c-1)}$", zorder=6)
    ax.axvline(1.0 / 3.0, ymin=0, ymax=(1.5 - 1.0) / (y_top - 1.0), color="#842029", lw=1.6, ls=":", zorder=6)

    # Key points
    ax.scatter([1.0 / 3.0], [1.5], color="#842029", s=45, zorder=8)
    ax.scatter([3.0 / 7.0], [1.75], color="#b02a37", s=50, zorder=8)
    ax.scatter([c_star], [a_star], color="#000000", s=70, marker="*", zorder=9, label=r"Triple point $(c_\star, a_\star) \approx (0.8087, 1.1675)$")

    # Regime labels
    ax.text(0.16, 1.08, "I. Never-Sharp\n" + r"($c \leq \frac{1}{3}$)", fontsize=9.2, ha="center", color="#6b141a", fontweight="bold")
    ax.text(0.79, 2.72, "II. Hypercontractively Rigid\n" + r"($\rho_{\mathrm{LS}}(Q_{a,c}) = 1$, all $1<p<q$)", fontsize=9.6, ha="center", color="#084298", fontweight="bold")
    ax.text(0.51, 1.15, "III. Local (2nd-Order)\nPhase Transition", fontsize=9.3, ha="center", color="#664d03", fontweight="bold")
    ax.annotate("IV. Pure Non-Local (1st-Order)\n" + r"($\Delta < 0$ everywhere)",
                xy=(0.94, 1.38), xytext=(0.74, 1.98),
                arrowprops=dict(arrowstyle="->", color="#0f5132", lw=1.3),
                fontsize=8.9, color="#0f5132", fontweight="bold", ha="center",
                bbox=dict(boxstyle="round,pad=0.25", fc="white", ec="#0f5132", alpha=0.92))
    ax.annotate(r"$(3/7, 7/4)$", xy=(3.0 / 7.0, 1.75), xytext=(0.24, 2.02),
                arrowprops=dict(arrowstyle="->", color="#b02a37", lw=1.1), fontsize=8.8, color="#b02a37")
    ax.annotate(r"$(1/3, 3/2)$", xy=(1.0 / 3.0, 1.5), xytext=(0.15, 1.62),
                arrowprops=dict(arrowstyle="->", color="#842029", lw=1.1), fontsize=8.8, color="#842029")
    ax.text(0.24, 2.34, r"Inadmissible ($a > \frac{1}{1-c}$)", fontsize=9.0, color="#555555", ha="center",
            bbox=dict(boxstyle="round,pad=0.2", fc="white", ec="none", alpha=0.88))

    ax.set_xlim(0.0, 0.99)
    ax.set_ylim(1.0, y_top)
    ax.set_xlabel(r"Outer-state total mass $c = 1 - \nu_c(0)$")
    ax.set_ylabel(r"Second eigenvalue ratio $a = |\lambda_2| / |\lambda_1|$")
    ax.set_title(r"Complete Two-Parameter Phase Diagram of Three-State TMV Chains $Q_{a,c}$")
    ax.legend(loc="upper left", framealpha=0.94, edgecolor="#cccccc")
    ax.grid(True, alpha=0.25, ls=":")
    fig.tight_layout()
    fig.savefig(OUT_DIR / "fig1_ac_phase_diagram.pdf")
    plt.close(fig)


def make_fig2() -> None:
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(10.2, 4.2))

    # Left panel: Hybrid band c = 0.81 showing exact crossing of a_loc(c, p) and a_nl(c, p)
    ps = np.linspace(1.005, 1.995, 500)
    c_hyb = 0.81
    al = [a_loc_cp(c_hyb, p) for p in ps]
    an = [a_nl_cp(c_hyb, p) for p in ps]
    ax1.plot(ps, al, color="#b02a37", lw=2.0, label=r"Local curve $a_{\mathrm{loc}}(0.81, p)$")
    ax1.plot(ps, an, color="#0f5132", lw=2.0, ls="--", label=r"Non-local curve $a_{\mathrm{nl}}(0.81, p)$")
    ax1.fill_between(ps, np.maximum(al, an), 1.185, color="#cfe2ff", alpha=0.55, label="Sharp regime")
    # Crossing point
    p_cross = brentq(lambda p: a_loc_cp(c_hyb, p) - a_nl_cp(c_hyb, p), 1.05, 1.9)
    a_cross = a_loc_cp(c_hyb, p_cross)
    ax1.scatter([p_cross], [a_cross], color="#000000", s=55, zorder=8)
    ax1.axhline(1.13, color="#6c757d", lw=1.0, ls=":")
    ax1.axhline(1.16, color="#6c757d", lw=1.0, ls=":")
    ax1.annotate(f"Switch $(p,a)\\approx({p_cross:.2f},{a_cross:.4f})$",
                 xy=(p_cross, a_cross), xytext=(1.34, 1.095),
                 arrowprops=dict(arrowstyle="->", color="black", lw=1.1), fontsize=8.5)
    ax1.text(1.70, 1.125, r"$a=1.13$: Local wins", fontsize=8.3, color="#b02a37")
    ax1.text(1.03, 1.163, r"$a=1.16$: Non-local wins", fontsize=8.3, color="#0f5132")
    ax1.set_xlim(1.0, 2.0)
    ax1.set_ylim(1.04, 1.182)
    ax1.set_xlabel(r"Exponent $p \in (1, 2)$")
    ax1.set_ylabel(r"Eigenvalue ratio $a$")
    ax1.set_title(r"Hybrid Band $c = 0.81 \in (c_\star, c_{\star\star})$: Mechanism Switch")
    ax1.legend(loc="lower right", framealpha=0.94)
    ax1.grid(True, alpha=0.25, ls=":")

    # Right panel: Pure non-local first-order transition at c = 0.99, a = 2 (Delta < 0 for all p<q!)
    qs = np.linspace(2.05, 10.5, 400)
    c_val = 0.99
    a_val = 2.0
    u = c_val / (1.0 - c_val)
    # Compute ||P_{tau(2,q)}||_{2->q} on even subspace vs q
    ratios = []
    for q in qs:
        ra = (q - 1.0) ** (-a_val / 2.0)
        # Check max over f = (x, 1) on Bern(1-c, c)
        xs = np.concatenate([np.linspace(0.0, 5.0, 40), np.geomspace(5.0, 1e4, 120)])
        best = 1.0
        for x in xs:
            m = (1.0 - c_val) * x + c_val
            pf0 = m + ra * (x - m)
            pf1 = m + ra * (1.0 - m)
            lq = ((1.0 - c_val) * pf0**q + c_val * pf1**q) ** (1.0 / q)
            l2 = math.sqrt((1.0 - c_val) * x * x + c_val)
            if lq / l2 > best:
                best = lq / l2
        ratios.append(best)
    q_star = brentq(lambda q: (q - 1.0)**(-a_val) - u * (u**(2.0 / q) - 1.0) / (u * u - u**(2.0 / q)), 2.5, 10.0)
    ax2.plot(qs, ratios, color="#0f5132", lw=2.2, label=r"$\|P_{\tau(2,q)}\|_{L^2 \to L^q}$ for $Q_{2,\,0.99}$")
    ax2.axhline(1.0, color="#333333", lw=1.0, ls="--")
    ax2.axvline(q_star, color="#b02a37", lw=1.4, ls=":", label=rf"First-order threshold $q_\star \approx {q_star:.3f}$")
    ax2.fill_between(qs, 1.0, ratios, where=np.array(ratios) > 1.0, color="#d1e7dd", alpha=0.8)
    ax2.scatter([3.0], [1.094337], color="#b02a37", s=45, zorder=7)
    ax2.annotate(r"Witness $f=(83,1,1)$" + "\n" + r"ratio $\geq 1.0943$",
                 xy=(3.0, 1.094337), xytext=(4.35, 1.076),
                 arrowprops=dict(arrowstyle="->", color="#b02a37", lw=1.1), fontsize=8.3, color="#b02a37")
    ax2.text(8.7, 1.018, "Sharp\n" + r"($\|P_\tau\|=1$)", ha="center", fontsize=8.8, color="#084298", fontweight="bold")
    ax2.set_xlim(2.0, 10.5)
    ax2.set_ylim(0.99, 1.125)
    ax2.set_xlabel(r"Target exponent $q > 2$")
    ax2.set_ylabel(r"Operator norm $\|P_{\tau(2,q)}\|_{L^2(\nu_c) \to L^q(\nu_c)}$")
    ax2.set_title(r"Pure Non-Local Transition: $(c, a) = (0.99, 2)$")
    ax2.legend(loc="upper right", framealpha=0.94)
    ax2.grid(True, alpha=0.25, ls=":")

    fig.tight_layout()
    fig.savefig(OUT_DIR / "fig2_mechanism_competition.pdf")
    plt.close(fig)


def make_fig3() -> None:
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(10.2, 4.1))

    # Left panel: Non-odd branch a_max(c), a_loc(c), and kurtosis k4(c)
    cs = np.linspace(0.515, 0.998, 500)
    a_max_no = 1.5 + 0.5 * np.sqrt(3.0 / (2.0 * cs - 1.0))
    a_loc_no = (14.0 * cs - 9.0 * cs**2 - 4.0) / (5.0 * cs - 3.0 * cs**2 - 1.0)
    k4_no = (14.0 * cs - 9.0 * cs**2 - 4.0) / (cs * (2.0 - cs))

    ax1.fill_between(cs, 1.0, a_loc_no, color="#fff3cd", alpha=0.85, label=r"Locally unstable ($a < a_{\mathrm{loc}}^{\mathrm{no}}$)")
    ax1.fill_between(cs, a_loc_no, np.minimum(a_max_no, 5.0), color="#e2e3e5", alpha=0.65, label=r"Admissible & locally stable")
    ax1.plot(cs, np.minimum(a_max_no, 5.0), color="#222222", lw=2.0, label=r"$a_{\max}^{\mathrm{no}}(c) = \frac{3}{2} + \frac{1}{2}\sqrt{\frac{3}{2c-1}}$")
    ax1.plot(cs, a_loc_no, color="#b02a37", lw=2.0, label=r"$a_{\mathrm{loc}}^{\mathrm{no}}(c) = \frac{14c-9c^2-4}{5c-3c^2-1}$")
    ax1.plot(cs, k4_no, color="#0d6efd", lw=1.6, ls="--", label=r"Kurtosis $\kappa_4^{\mathrm{no}}(c) \leq 5-2\sqrt{3}$")
    ax1.scatter([0.875], [1.3], color="#0f5132", s=50, marker="s", zorder=8, label=r"Non-local LSI break $(c=\frac{7}{8}, a=\frac{13}{10})$")
    ax1.set_xlim(0.5, 1.0)
    ax1.set_ylim(1.0, 4.5)
    ax1.set_xlabel(r"Parameter $c \in (1/2, 1)$")
    ax1.set_ylabel(r"Spectral ratio $a$ / Kurtosis $\kappa_4$")
    ax1.set_title(r"Non-Odd TMV Branch $Q_{a,c}^{\mathrm{no}}$: Admissibility & Local Threshold")
    ax1.legend(loc="upper right", fontsize=8.0, framealpha=0.94)
    ax1.grid(True, alpha=0.25, ls=":")

    # Right panel: Delta-function LSI impossibility near c -> 1^-
    c_zoom = np.linspace(0.92, 0.9985, 400)
    t_zoom = np.sqrt((2.0 * c_zoom - 1.0) / 3.0)
    two_q01 = 2.0 * c_zoom / (1.0 - t_zoom)
    log_inv = np.log(1.0 / (1.0 - c_zoom))
    c_no_star = brentq(lambda c: math.log(1.0 / (1.0 - c)) - 2.0 * c / (1.0 - math.sqrt((2.0 * c - 1.0) / 3.0)), 0.98, 0.995)

    ax2.plot(c_zoom, two_q01, color="#222222", lw=2.0, label=r"Max Dirichlet rate $2 Q_{01}(a_{\max}^{\mathrm{no}}) = \frac{2c}{1-t}$")
    ax2.plot(c_zoom, log_inv, color="#b02a37", lw=2.0, ls="--", label=r"Entropy rate $\log\frac{1}{1-c}$ of $\mathbf{1}_{\{0\}}$")
    ax2.fill_between(c_zoom, two_q01, log_inv, where=log_inv > two_q01, color="#f8d7da", alpha=0.85, label=r"LSI rigidity impossible ($\rho_{\mathrm{LS}} < 1$)")
    ax2.axvline(c_no_star, color="#842029", lw=1.3, ls=":")
    ax2.scatter([3187.0 / 3200.0], [3187.0 / 680.0], color="#0f5132", s=50, zorder=8)
    ax2.annotate(r"Rational witness $c=\frac{3187}{3200}$" + "\n" + r"($2Q_{01}<5<\log\frac{3200}{13}$)",
                 xy=(3187.0 / 3200.0, 3187.0 / 680.0), xytext=(0.930, 4.92),
                 arrowprops=dict(arrowstyle="->", color="#0f5132", lw=1.1), fontsize=8.2, color="#0f5132")
    ax2.annotate(rf"$c_{{\mathrm{{no}}}}^\star \approx {c_no_star:.5f}$",
                 xy=(c_no_star, 4.62), xytext=(0.953, 2.75),
                 arrowprops=dict(arrowstyle="->", color="#842029", lw=1.1), fontsize=8.5, color="#842029")
    ax2.set_xlim(0.92, 0.999)
    ax2.set_ylim(2.4, 6.6)
    ax2.set_xlabel(r"Parameter $c \to 1^-$")
    ax2.set_ylabel("Normalized Dirichlet vs. Entropy rate")
    ax2.set_title(r"Non-Odd LSI Impossibility ($c > c_{\mathrm{no}}^\star$)")
    ax2.legend(loc="upper left", fontsize=8.0, framealpha=0.94)
    ax2.grid(True, alpha=0.25, ls=":")

    fig.tight_layout()
    fig.savefig(OUT_DIR / "fig3_nonodd_branch.pdf")
    plt.close(fig)


if __name__ == "__main__":
    make_fig1()
    make_fig2()
    make_fig3()
    print("[FIGURES OK] Generated fig1_ac_phase_diagram.pdf, fig2_mechanism_competition.pdf, fig3_nonodd_branch.pdf")
