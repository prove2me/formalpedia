-- Prove2me | Definitions.hex_db.hex_9a.Def_ScreeningTollsDamages_FeasiblePair
-- name    : ScreeningTollsDamages_FeasiblePair
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-17T21:59:19.193721+00:00
-- url     : https://prove2.me/theorems/db9af0bf-2d3e-5f41-980c-10eae2f6072f
-- title:
--   Feasible pairs $(z, U_A)$, welfare in boundary form (12), and the indirect utility (15)
-- statement:
--   $(z, U_A)$ is **feasible** if some feasible mechanism satisfying Assumption 2 has A-indirect utility $U_A$, participation cutoff $\underline a$ and boundary $z : [\underline a, \bar a] \to [\underline b, 1]$, so that $U_A(a) = U_B(z(a))$ on $[\underline a, \bar a]$ (13) (Section 6 normalizes $\bar b = 1$). Total welfare in boundary form: $U_A(1) - \int_0^1 U_A'(a) F(a, \hat z(a))\,da$ (12). The indirect utility (15): $U_A' = 0$ on $(0, \underline a)$, $m(a) k$ on $(\underline a, \bar a)$, $1$ on $(\bar a, 1)$, with $m(a) = \exp(\int_{\underline a}^a \max[0, z''/z'] ds) \prod_{t \le a,\ z'_+(t) > z'_-(t)} z'_+(t)/z'_-(t)$ and $k = 1/\max\{m(\bar a), m(\bar a)/z'_-(\bar a)\}$; $U_A(a) = \int_0^a U_A'$. Right and left derivatives are written $f'_+$, $f'_-$.
--
--   **Formalization Note** The product in $m$ runs over the upward kinks $t$ of $z$ in the open interval $(\underline a, \bar a)$ with $t \le a$ ($z'_+(\bar a)$ is undefined since $z$ ends at $\bar a$).
-- source:
--   Filip Tokarski, Screening with Tolls and Damages, arXiv:2508.04456v6, Section 6, pp. 21-23 (equations (12), (13), (15))

import Mathlib
import Definitions.hex_62.hex_ec.Def_ScreeningTollsDamages_Mechanism
import Definitions.hex_a6.hex_34.Def_ScreeningTollsDamages_PiecewiseCkOn
import Definitions.hex_66.hex_b2.Def_ScreeningTollsDamages_Assumption1
import Definitions.hex_bd.hex_1f.Def_ScreeningTollsDamages_IsBoundaryOf

namespace ScreeningTollsDamages

open Mechanism

/-- The right derivative `f′₊(a)` (derivative within `[a, ∞)`). -/
noncomputable def rderiv (f : ℝ → ℝ) (a : ℝ) : ℝ := derivWithin f (Set.Ici a) a

/-- The left derivative `f′₋(a)` (derivative within `(−∞, a]`). -/
noncomputable def lderiv (f : ℝ → ℝ) (a : ℝ) : ℝ := derivWithin f (Set.Iic a) a

/-- A **feasible pair** `(z, U_A)` (arXiv:2508.04456v6, p. 22): some feasible mechanism whose
quality rule satisfies Assumption 2 has A-indirect utility `U_A` on `[0, 1]`, participation
cutoff `a̲` and boundary `z : [a̲, ā] → [b̲, 1]`, so that `U_A(a) = U_B(z(a))` for all
`a ∈ [a̲, ā]` (equation (13)). Section 6 normalizes the end point of the boundary to `b̄ = 1`
(p. 21). The type distribution has density `f` (Assumption 1). -/
def FeasiblePair (f : ℝ → ℝ → ℝ) (sA sB alo ahi : ℝ) (z UA : ℝ → ℝ) : Prop :=
  ∃ M : Mechanism, M.Feasible (typeSquare 1) (densityMeasure 1 f) sA sB ∧ Assumption2 1 M ∧
    cutA M = alo ∧ IsBoundaryOf M ahi 1 z ∧ ∀ a ∈ Set.Icc (0 : ℝ) 1, indA M a = UA a

/-- **Total welfare** in boundary form (12) (p. 21):
`U_A(1) − ∫_0^1 U_A′(a) F(a, ẑ(a)) da`, with `ẑ` the extended boundary of
`z : [a̲, ā] → [b̲, 1]` and `F` the c.d.f. of the distribution with density `f`. -/
noncomputable def welfare12 (f : ℝ → ℝ → ℝ) (alo ahi : ℝ) (z UA : ℝ → ℝ) : ℝ :=
  UA 1 - ∫ a in (0 : ℝ)..1, deriv UA a * cdf (densityMeasure 1 f) a (zhat alo ahi z a)

/-- `m(a) = exp(∫_{a̲}^a max[0, z″(s)/z′(s)] ds) · ∏_{t ≤ a, z′₊(t) > z′₋(t)} z′₊(t)/z′₋(t)`
(Lemma 4, p. 23). The product runs over the upward kinks `t` of `z` in the interior `(a̲, ā)` of
its domain with `t ≤ a`. -/
noncomputable def mFun (alo ahi : ℝ) (z : ℝ → ℝ) (a : ℝ) : ℝ :=
  Real.exp (∫ s in alo..a, max 0 (deriv (deriv z) s / deriv z s)) *
    ∏ᶠ (t : ℝ) (_ : t ∈ Set.Ioo alo ahi ∧ t ≤ a ∧ lderiv z t < rderiv z t),
      rderiv z t / lderiv z t

/-- `k = 1 / max{m(ā), m(ā)/z′₋(ā)}` (Lemma 4, p. 23). -/
noncomputable def kConst (alo ahi : ℝ) (z : ℝ → ℝ) : ℝ :=
  1 / max (mFun alo ahi z ahi) (mFun alo ahi z ahi / lderiv z ahi)

/-- The marginal utility (15) (p. 23): `U_A′(a) = 0` on `(0, a̲)`, `m(a)·k` on `(a̲, ā)` and `1`
on `(ā, 1)`. (Its values at the two break points do not affect `U_A`.) -/
noncomputable def margUA15 (alo ahi : ℝ) (z : ℝ → ℝ) (a : ℝ) : ℝ :=
  if a < alo then 0 else if a < ahi then mFun alo ahi z a * kConst alo ahi z else 1

/-- The A-indirect utility defined by (15): `U_A(a) = ∫_0^a U_A′(t) dt` (so `U_A = 0` on
`[0, a̲]`). -/
noncomputable def UA15 (alo ahi : ℝ) (z : ℝ → ℝ) (a : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..a, margUA15 alo ahi z t

end ScreeningTollsDamages


