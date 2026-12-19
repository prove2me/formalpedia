-- Prove2me | Definitions.hex_7b.hex_48.Def_LogUtilityMarketMaker_CLUM
-- name    : LogUtilityMarketMaker_CLUM
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-18T17:29:15.930053+00:00
-- url     : https://prove2.me/theorems/7b4831b8-9b65-57c1-9910-0e32ba615c32
-- title:
--   CLUM cost function $C(q)$ (Equation (1)), $q_{\max}$, $s_{q_{\max}}$, $U_1$, $U_2$ and outcome prices
-- statement:
--   Let $\Omega$ be a finite set of $N=|\Omega|$ outcomes and $q:\Omega\to\mathbb R$ a market state ($q_\omega$ is the total quantity paying out on outcome $\omega$). Write $q_{\max}=\max_\omega q_\omega$ and
--   $$U(c)=\frac1N\sum_{\omega}\log(c-q_\omega)$$
--   (natural logarithm). For an initial cost $C_0>0$ the **Constant Log Utility Market Maker** cost $C(q)$ is the solution $c>q_{\max}$ of Equation (1), $U(c)=\log C_0$. Since $U$ is continuous and strictly increasing on $(q_{\max},\infty)$, tends to $-\infty$ at $q_{\max}^+$ and to $+\infty$ at $\infty$, the root exists and is unique; it is defined as
--   $$C(q)=\inf\{c>q_{\max} : \log C_0\le U(c)\},$$
--   which equals the root.
--
--   Section 3 quantities: $s_{q_{\max}}=|\{\omega: q_\omega=q_{\max}\}|$, $U_1(c)=\frac{s_{q_{\max}}}{N}\log(c-q_{\max})$, $U_2(c)=\frac1N\sum_{\omega:q_\omega<q_{\max}}\log(c-q_\omega)$, so $U=U_1+U_2$ on $(q_{\max},\infty)$.
--
--   The instantaneous price of the indicator security of $\omega$ is
--   $$p_\omega=\frac{1/(C(q)-q_\omega)}{\sum_\sigma 1/(C(q)-q_\sigma)}.$$
--   A security $s$ (a set of outcomes) has price $p_s=\sum_{\omega\in s}p_\omega$, and moving the market from state $q'$ to state $q$ costs $C(q)-C(q')$.
--
--   **Formalization Note.** $q_{\max}$ is `⨆ ω, q ω`, the maximum for a nonempty finite outcome set (every statement assumes at least one outcome). The paper prints the price as $-\partial C/\partial q_\omega$; the positive ratio it equals on the right-hand side is used.
-- source:
--   Papireddygari, Wang, Waggoner and Pennock, Efficiency of Constant Log Utility Market Makers, arXiv:2510.12952v1, §1.1 (PDF pp. 2–3), Equation (1); §3 (PDF p. 5)

import Mathlib

namespace LogUtilityMarketMaker

open Finset

/-! # The Constant Log Utility Market Maker (CLUM)

Papireddygari, Wang, Waggoner, Pennock, *Efficiency of Constant Log Utility Market Makers*,
arXiv:2510.12952v1, §1.1 (PDF pp. 2–3, Equation (1) and the prices) and §3 (PDF p. 5, the
quantities `q_max`, `s_qmax`, `U₁`, `U₂`, `U`).

Outcomes form a finite type `Ω` (the paper's `{1, …, N}`, `N = |Ω|`); a market state is
`q : Ω → ℝ`, `q ω` being the total quantity of shares that pay out on outcome `ω`. -/

variable {Ω : Type*} [Fintype Ω]

/-- `q_max = max_ω q ω`, the largest quantity sold on any one outcome (a maximum over a finite
nonempty outcome set; every statement of the mission has at least one outcome). -/
noncomputable def qmax (q : Ω → ℝ) : ℝ := ⨆ ω, q ω

/-- `U(c) = (1/N) · Σ_ω log(c − q ω)`, the left-hand side of Equation (1) (natural logarithm). -/
noncomputable def utility (q : Ω → ℝ) (c : ℝ) : ℝ :=
  (1 / (Fintype.card Ω : ℝ)) * ∑ ω, Real.log (c - q ω)

/-- **The CLUM cost function `C(q)` (Equation (1)).** `C(q)` is the solution `c > q_max` of
`(1/N) · Σ_j log(c − q_j) = log C₀`. On `(q_max, ∞)` the map `c ↦ U(c)` is continuous and strictly
increasing, tends to `−∞` as `c ↓ q_max` and to `+∞` as `c → ∞`, so for `C₀ > 0` and at least one
outcome the root exists and is unique; it is the infimum of the super-level set
`{c > q_max | log C₀ ≤ U(c)}`, which is how it is defined here (a total definition equal to the root,
with no proof obligation). -/
noncomputable def cost (C0 : ℝ) (q : Ω → ℝ) : ℝ :=
  sInf {c : ℝ | qmax q < c ∧ Real.log C0 ≤ utility q c}

/-- The amount a cost-function market maker charges for moving the market from state `q'` to
state `q` (the bundle `r = q − q'`): `C(q) − C(q')` (§1.1, PDF p. 2). -/
noncomputable def tradeCost (C0 : ℝ) (q' q : Ω → ℝ) : ℝ :=
  cost C0 q - cost C0 q'

open Classical in
/-- `s_qmax = |{j : q_j = q_max}|`, the number of outcomes on which the maximum quantity was sold
(§3, PDF p. 5). -/
noncomputable def sqmax (q : Ω → ℝ) : ℕ :=
  (univ.filter (fun ω => q ω = qmax q)).card

/-- `U₁(c) = (s_qmax / N) · log(c − q_max)` (§3, PDF p. 5). -/
noncomputable def U1 (q : Ω → ℝ) (c : ℝ) : ℝ :=
  ((sqmax q : ℝ) / (Fintype.card Ω : ℝ)) * Real.log (c - qmax q)

open Classical in
/-- `U₂(c) = (1/N) · Σ_{j : q_j < q_max} log(c − q_j)` (§3, PDF p. 5). -/
noncomputable def U2 (q : Ω → ℝ) (c : ℝ) : ℝ :=
  (1 / (Fintype.card Ω : ℝ)) * ∑ ω ∈ univ.filter (fun ω => q ω < qmax q), Real.log (c - q ω)

/-- The instantaneous price of the Arrow–Debreu (indicator) security of outcome `ω`
(§1.1, PDF p. 3): `p_ω = (1/(C(q) − q_ω)) / Σ_σ 1/(C(q) − q_σ)`. The paper prints the left-hand
side as `−∂C/∂q_ω`; the value used throughout is this positive ratio. All denominators are
positive because `C(q) > q_max`. -/
noncomputable def outcomePrice (C0 : ℝ) (q : Ω → ℝ) (ω : Ω) : ℝ :=
  (1 / (cost C0 q - q ω)) / ∑ σ, 1 / (cost C0 q - q σ)

/-- The instantaneous price of a security `s` (the set of outcomes on which it pays `1`):
`p_s = Σ_{j ∈ s} p_j` (§1.1, PDF p. 3). -/
noncomputable def securityPrice (C0 : ℝ) (q : Ω → ℝ) (s : Finset Ω) : ℝ :=
  ∑ ω ∈ s, outcomePrice C0 q ω

end LogUtilityMarketMaker


