-- Prove2me | Definitions.hex_68.hex_23.Def_ChoresWMMS_TwoAgent
-- name    : ChoresWMMS_TwoAgent
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-17T21:51:03.274815+00:00
-- url     : https://prove2.me/theorems/6823f44a-21a3-53b6-8f90-058358cbee0e
-- title:
--   Two agents: opt(I), the class Σ(α) and the piecewise curve of Theorem 6
-- statement:
--   $\mathrm{opt}(I)$ is the least $\rho\ge1$ for which some allocation satisfies $v_i(X_i)\le\rho\,\mathrm{WMMS}_i$ for every agent. For $\alpha\ge1$, the set of worst-case ratios collects $\mathrm{opt}(I)$ over all two-agent instances $I\in\Sigma(\alpha)$ (any finite item set, positive weights with $w_1=\alpha w_2$, nonnegative costs); the paper's $f(\alpha)$ is its maximum. The piecewise function of Theorem 6 is $\tfrac12+\tfrac\alpha2$ on $[1,\tfrac{\sqrt5+1}2)$, $1+\tfrac1{2\alpha}$ on $[\tfrac{\sqrt5+1}2,\sqrt2+1)$, $\tfrac\alpha2$ on $[\sqrt2+1,\sqrt3+1)$ and $1+\tfrac1\alpha$ on $[\sqrt3+1,\infty)$.
-- source:
--   Bo Li, Fangxiao Wang and Shiji Xing, Constant Weighted Maximin Share Approximations for Chores, arXiv:2510.06581v2, Section 6, p. 18

import Definitions.hex_8c.hex_90.Def_ChoresWMMS_Model

/-!
# Two agents: the optimal ratio `opt(I)`, the class `Σ(α)` and the piecewise curve

arXiv:2510.06581v2, Section 6 (p. 18).

* `IsOptimalRatio I r`: `r = opt(I) = min {ρ ≥ 1 : some allocation is ρ-WMMS}` (the range
  `ρ ≥ 1` is that of Definition 1; the minimum exists because there are finitely many
  allocations).
* `worstCaseRatios α`: the values `opt(I)` over all two-agent instances `I ∈ Σ(α)` (any finite
  item set, positive weights with `w_1 = α w_2`, nonnegative costs). The paper's `f(α)` is the
  maximum of this set; Theorem 6 asserts that the maximum exists and equals `twoAgentFormula α`.
* `twoAgentFormula`: the piecewise function displayed in Theorem 6 (p. 18), with the printed
  half-open pieces. It is used for the bounds of Lemmas 3 and 4.
-/

noncomputable section

namespace ChoresWMMS

/-- `r = opt(I) = min {ρ ≥ 1 | ∃ allocation X, v_i(X_i) ≤ ρ · WMMS_i for all i}` (p. 18). -/
def IsOptimalRatio {N M : Type} [Fintype N] [DecidableEq N] [Nonempty N] [Fintype M]
    [DecidableEq M] (I : Instance N M) (r : ℝ) : Prop :=
  IsLeast {ρ : ℝ | 1 ≤ ρ ∧ ∃ A : M → N, IsApproxWMMS I ρ A} r

/-- `{opt(I) | I ∈ Σ(α)}`: the optimal ratios of all two-agent instances (agents `0 = a_1`,
`1 = a_2`) with `w_1 / w_2 = α`. -/
def worstCaseRatios (α : ℝ) : Set ℝ :=
  {r | ∃ (m : ℕ) (I : Instance (Fin 2) (Fin m)),
    I.Valid ∧ I.w 0 = α * I.w 1 ∧ IsOptimalRatio I r}

/-- The piecewise function of Theorem 6 (p. 18):
`1/2 + α/2` on `[1, (√5+1)/2)`, `1 + 1/(2α)` on `[(√5+1)/2, √2+1)`, `α/2` on `[√2+1, √3+1)`
and `1 + 1/α` on `[√3+1, ∞)`. -/
def twoAgentFormula (α : ℝ) : ℝ :=
  if α < (Real.sqrt 5 + 1) / 2 then 1 / 2 + α / 2
  else if α < Real.sqrt 2 + 1 then 1 + 1 / (2 * α)
  else if α < Real.sqrt 3 + 1 then α / 2
  else 1 + 1 / α

end ChoresWMMS


