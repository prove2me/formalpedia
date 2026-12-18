-- Prove2me | Definitions.hex_e8.hex_5b.Def_ScreeningTollsDamages_example1Density
-- name    : ScreeningTollsDamages_example1Density
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-17T21:58:08.602661+00:00
-- url     : https://prove2.me/theorems/e85b339c-b23f-5091-a98c-c95b7ede0c48
-- title:
--   The densities of Examples 1 and 2
-- statement:
--   Example 1: $f(a,b) = \varepsilon \cdot 2/(1/2 - \varepsilon)^2$ if $b - a \ge 1/2 + \varepsilon$, $(1/3) \cdot 2/(\varepsilon - \varepsilon^2)$ if $b - a \in [1/2, 1/2 + \varepsilon)$, $(8/7)(2/3 - \varepsilon)$ if $b - a < 1/2$. Example 2: $f_\lambda(a,b) = e^{\lambda a b} / \int_{[0,1]^2} e^{\lambda a' b'}\,d(a',b')$.
-- source:
--   Filip Tokarski, Screening with Tolls and Damages, arXiv:2508.04456v6, Example 1, p. 13; Example 2, p. 20

import Mathlib
import Definitions.hex_62.hex_ec.Def_ScreeningTollsDamages_Mechanism

open MeasureTheory

namespace ScreeningTollsDamages

/-- The density of **Example 1** (arXiv:2508.04456v6, p. 13):
`f(a, b) = ε · 2/(1/2 − ε)²` if `b − a ≥ 1/2 + ε`; `(1/3) · 2/(ε − ε²)` if
`b − a ∈ [1/2, 1/2 + ε)`; `(8/7)(2/3 − ε)` if `b − a < 1/2`. -/
noncomputable def example1Density (ε : ℝ) (a b : ℝ) : ℝ :=
  if 1 / 2 + ε ≤ b - a then ε * (2 / (1 / 2 - ε) ^ 2)
  else if 1 / 2 ≤ b - a then 1 / 3 * (2 / (ε - ε ^ 2))
  else 8 / 7 * (2 / 3 - ε)

/-- The density of **Example 2** (p. 20): `f_λ(a, b) ∝ e^{λab}` on `[0, 1]²`, normalized,
`f_λ(a, b) = e^{λab} / ∫_{[0,1]²} e^{λ a' b'} d(a', b')`. -/
noncomputable def example2Density (lam : ℝ) (a b : ℝ) : ℝ :=
  Real.exp (lam * a * b) / ∫ p in typeSquare 1, Real.exp (lam * p.1 * p.2)

end ScreeningTollsDamages


