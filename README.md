# Local Versus Non-Local Phase Transitions in Optimal Hypercontractivity and Exact Logarithmic Sobolev Rigidity on Three-State Markov Chains

[![CI](https://github.com/lluiseriksson/three-state-hypercontractivity-phases/actions/workflows/ci.yml/badge.svg)](https://github.com/lluiseriksson/three-state-hypercontractivity-phases/actions/workflows/ci.yml)
[![License: MIT](https://img.shields.io/badge/License-MIT-blue.svg)](LICENSE)

Companion verification repository for:

> **Lluis Eriksson**, *Local Versus Non-Local Phase Transitions in Optimal Hypercontractivity and Exact Logarithmic Sobolev Rigidity on Three-State Markov Chains* (2026).

## Main Results Verified

1. **Theorem 1.1 (Complete Two-Mechanism $(p,2)$ and $(2,q)$ Phase Diagram on $\mathcal{D}$):**
   For the complete two-parameter reflection-symmetric three-state TMV family $Q_{a,c}$ ($0 < c < 1$, $1 < a \le \frac{1}{1-c}$) of Cao--Fan--Han--Qiu--Wang (`arXiv:2609.15553`), optimal $(p,2)$-hypercontractivity holds if and only if *both* the local quartic criterion $(p-1)^{a-1} \le \frac{2p+3c-3}{3-p+3c(p-1)}$ and Oleszkiewicz's non-local biased-Bernoulli criterion $(p-1)^a \le \sigma_{2,p/(p-1)}(1-c)^2$ hold. Both threshold curves are strictly increasing bijections on $(1,2)$, yielding four exact regimes including pure first-order (non-local) phase transitions at arbitrarily large $a \gg 7/4$ and local phase transitions down to $a \to 1^+$.
2. **Theorem 1.3 (Exact Subcritical $t_{\mathrm{opt}}$, First-Order Slope Jump, Exact $\rho_{\mathrm{LS}}$, and $N$-Fold Tensorization):**
   Extending symmetry of maximizers to all $t \ge \tau(p,2)$, we determine the exact closed-form optimal time $t_{\mathrm{opt}}^{(Q_{a,c}^{\oplus N})}(2,q) = \max\bigl(\tau(2,q), \frac{1}{2a}\log\frac{1}{\sigma_{2,q}(1-c)^2}\bigr)$ whenever $\widetilde{\Delta}(a,c;p,2) \le 0$ (and for all $q > 2$ across $a \ge a_{\mathrm{loc}}(c)$), prove that every non-local transition is rigorously first-order with explicit positive slope jump $\frac{a - H(p_\star-1)}{2a(q_\star-1)} > 0$ (certified at $(c,a)=(99/100,2)$ as $0.0191614295\ldots$), and determine the exact closed-form logarithmic Sobolev constant $\rho_{\mathrm{LS}}(Q_{a,c}^{\oplus N}) = \min\bigl(1, \frac{2a(2c-1)}{\log(c/(1-c))}\bigr)$ across all $c \in [c_\star, 1)$, $1 < a \le \frac{1}{1-c}$, and all $N \ge 1$.
3. **Theorem 1.4 (Exact LSI Rigidity Phase Diagram, Triple Point & Unique Hybrid-Band Switch):**
   $\rho_{\mathrm{LS}}(Q_{a,c}) = 1 \iff c \in [3/7, 1)$ and $a \ge \max\bigl(\frac{4}{1+3c}, \frac{\log(c/(1-c))}{2(2c-1)}\bigr)$, with unique codimension-2 triple point $(c_\star, a_\star) \approx (0.808717679, 1.167490172)$ and a pure-analytic monotone-likelihood-ratio proof of the exact three-zone global ordering and unique crossing $p_{\mathrm{sw}}(c)$ on the hybrid band $c \in (c_\star, c_{\star\star}) \approx (0.808718, 0.811387)$, plus a twelve-line direct proof for all $c \in [1/2, 1)$ via entropy chain-rule splitting and quadratic completion.
4. **Theorem 1.5 (Global $r$-LSI & Modified LSI Rigidity, Strict Unimodality & Sharp 2D One-Sided $(p,q)$ Wedges):**
   Via a completely direct generalized-binomial power-series and convexity proof (independent of Lagrange multipliers), we establish sharp global $r$-LSI rigidity $\rho_{r\text{-LS}}(Q_{a,c}^{\oplus N}) = 1$ for all $c \in [1/2, 1)$, $r \in (1,\infty)$, and $a \ge \max(4/(1+3c), a_{\mathrm{nl}}^{(r)}(c))$, as well as sharp modified LSI rigidity $\rho_{\mathrm{MLSI}}(Q_{a,c}^{\oplus N}) = 1$ as $r \to 1^+$. Via Gross's differential inequality, this resolves sharp 2D $(p,q)$-hypercontractivity across both purely one-sided wedges $1 < p < q \le r_-(a,c)$ and $r_+(a,c) \le p < q < \infty$ strictly outside $(p,2)/(2,q)$, even when $\rho_{\mathrm{LS}}(Q_{a,c}) < 1$ (certified at $(c,a)=(99/100,2)$ for $1 < p < q \le 4/3$ and $4 \le p < q < \infty$ despite $q_\star \approx 7.153$).
5. **Theorem 1.6 (Full 2D $(p,q)$ Structure, Gross Fourth-Order Identity & Universal $c \le 1/3$ Obstruction):**
   Exact duality $\widetilde{\Delta}(a,c;q',p') = \widetilde{\Delta}(a,c;p,q)/((p-1)(q-1))$, unconditional strict local stability $\widetilde{\Delta}(a,c;p,q) < 0$ for all $c \in [3/7, 1)$, $a \in [\frac{4}{1+3c}, \frac{1}{1-c}]$, and $1 < p < q < \infty$, and universal all-$(p,q)$ never-sharp obstruction for $0 < c \le 1/3$.
6. **Theorem 1.7 (Universal Kurtosis Law, Fifth-Order Asymmetry Obstruction & Non-Odd TMV Branch):**
   For arbitrary irreducible reversible three-state TMV chains, $a_{\mathrm{loc}}(Q) = \frac{4\kappa_4}{\kappa_4+3}$ ($\kappa_4 = \mathbb{E}_\pi[u_1^4]$), and whenever $\kappa_4 > 1$, the fifth moment $\kappa_5 = \mathbb{E}_\pi[u_1^5]$ vanishes iff $(S,\pi,Q)$ is reflection-symmetric ($Q_{a,c}$); for every non-reflection-symmetric chain (including *every* $c \in (1/2, 1) \setminus \{2/3\}$ on $Q_{a,c}^{\mathrm{no}}$), the universal fifth-order perturbation coefficient $-\kappa_5((\kappa_4-1)^2+80)/(90(\kappa_4-1)^2) \neq 0$ forces $\rho_{\mathrm{LS}}(Q) < 1$ strictly on an entire open interval above $a_{\mathrm{loc}}(Q)$. On $Q_{a,c}^{\mathrm{no}}$, exact admissibility is $1 < a \le \frac{3}{2} + \frac{1}{2}\sqrt{\frac{3}{2c-1}}$, $\kappa_4^{\mathrm{no}}(c) \le 5 - 2\sqrt{3} < 2$, and $\rho_{\mathrm{LS}}(Q_{a,c}^{\mathrm{no}}) < 1$ unconditionally for all $c > c_{\mathrm{no}}^\star \approx 0.990179$.

## Three Independent Verification Backends

| Backend | File | Scope | Command |
| :--- | :--- | :--- | :--- |
| **Backend A** | `src/verify_intervals.py` | 115-bit outward-rounded `mpmath.iv` enclosures ($c_\star, a_\star, c_{\star\star}, c_{\mathrm{no}}^\star$, 6 regime benchmarks, slope jump, exact $\rho_{\mathrm{LS}}$, 2D $r$-LSI/MLSI wedges, witnesses) | `python -u src/verify_intervals.py` |
| **Backend B** | `src/verify_zero_float.py` | AST-audited (`AST=(0,0,0,0)`) exact $\mathbb{Q}/\mathbb{Z}$ checks (690 exact rational/polynomial checks across B1--B7) | `python -u src/verify_zero_float.py` |
| **Backend C** | `lean/ThreeStateHypercontractivity.lean` | 30 constructive `Init`-only Lean 4.36.0 theorems over $\mathbb{Z}$ (`0 sorryAx`, `0 Classical.choice`, `0 ofReduceBool`) | `lean -DwarningAsError=true lean/ThreeStateHypercontractivity.lean` |

## Quick Verification

```bash
python -u src/verify_zero_float.py
python -u src/verify_intervals.py
lean -DwarningAsError=true lean/ThreeStateHypercontractivity.lean
pytest -W error -v
```

## License

Code and formalization are released under the [MIT License](LICENSE). The accompanying manuscript is released under CC-BY-4.0.
