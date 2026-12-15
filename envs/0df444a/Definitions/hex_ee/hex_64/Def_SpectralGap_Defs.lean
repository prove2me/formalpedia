-- Prove2me | Definitions.hex_ee.hex_64.Def_SpectralGap_Defs
-- name    : SpectralGap_Defs
-- status  : Definition
-- author  : @LG
-- created : 2026-12-15T17:10:42.80052+00:00
-- url     : https://prove2.me/theorems/ee646fde-f868-59c7-98c7-355bf345b4cd
-- title:
--   SU(2) spectral gap (source verbatim)
-- statement:
--   Transplanted verbatim from the source: SU2 = Matrix.specialUnitaryGroup (Fin 2) C with its Borel measurable space, and HasSpectralGap mu U (there is delta>0 such that for every continuous mean-zero f : SU2 -> R, delta * integral f^2 <= sum_j integral (f(U_j x) - f x)^2, the Dirichlet-form spectral gap of the symmetric translation sum).
-- source:
--   https://github.com/lefttosolve2/open-math-agents/blob/main/statements/wp-spectral-gap-conjecture.lean

import Mathlib

namespace SpectralGap

open Filter MeasureTheory

noncomputable section

abbrev SU2 := Matrix.specialUnitaryGroup (Fin 2) ℂ

instance : MeasurableSpace SU2 := borel SU2

/-- The gap below the constant eigenvalue of the symmetric sum of
translations, expressed by its Dirichlet form on mean-zero functions. -/
def HasSpectralGap {n : ℕ} (μ : Measure SU2) (U : Fin n → SU2) : Prop :=
  ∃ δ : ℝ, 0 < δ ∧
    ∀ f : ContinuousMap SU2 ℝ, (∫ x, f x ∂μ) = 0 →
      δ * (∫ x, (f x) ^ 2 ∂μ) ≤
        ∑ j, ∫ x, (f (U j * x) - f x) ^ 2 ∂μ

end

end SpectralGap


