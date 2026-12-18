-- Prove2me | Definitions.hex_9d.hex_ea.Def_DoubleDiagonal_BiasCoeff
-- name    : DoubleDiagonal_BiasCoeff
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-17T21:26:19.20486+00:00
-- url     : https://prove2.me/theorems/9deae1fb-90c2-5460-b717-a384164e5052
-- title:
--   First-order bias coefficients (Definition 3)
-- statement:
--   Definition 3: $\mathcal B_{DD}(a,\alpha_L)$ and $\mathcal B_{TSRN}(a,\alpha_L)$ are the derivatives of $\mathrm{Bias}_{DD}$ and $\mathrm{Bias}_{TSRN}$ in $\varepsilon$ at $\varepsilon=0$, taken within $\varepsilon\ge0$ (Assumption 2(iv)). Lean's `derivWithin` is $0$ where no derivative exists; Theorems 2 and 3 assert that the derivatives exist.
-- source:
--   arXiv:2610.41294v1, Definition 3, p. 12 (PDF 12)

import Mathlib
import Definitions.hex_66.hex_33.Def_DoubleDiagonal_Bias

/-!
# First-order bias coefficients (Chawla–Syrgkanis, Definition 3)

arXiv:2610.41294v1, Definition 3, p. 12.  The treatment size ranges over `ε ≥ 0`
(Assumption 2(iv)), so the derivative at `ε = 0` is the derivative within `[0, ∞)`.  Lean's
`derivWithin` is `0` where no derivative exists; the results that use these coefficients
assert the derivative's existence (`HasDerivWithinAt`) explicitly.
-/

namespace DoubleDiagonal

/-- `ℬ_DD(a, α_L) = d Bias_DD / dε |_{ε=0}` (Definition 3, p. 12), as a derivative within
`ε ≥ 0`. -/
noncomputable def biasCoeffDD (a αL : ℝ) : ℝ :=
  derivWithin (fun ε => biasDD a αL ε) (Set.Ici 0) 0

/-- `ℬ_TSRN(a, α_L) = d Bias_TSRN / dε |_{ε=0}` (Definition 3, p. 12), as a derivative within
`ε ≥ 0`. -/
noncomputable def biasCoeffTSRN (a αL : ℝ) : ℝ :=
  derivWithin (fun ε => biasTSRN a αL ε) (Set.Ici 0) 0

end DoubleDiagonal


