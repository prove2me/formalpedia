-- Prove2me | solution 1 for Noba2021.Bridges.classicalLevyRightContinue
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T18:36:27.042481+00:00
-- url     : https://prove2.me/submissions/1b305e30-0b13-40e1-8c15-03aa4110face

import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Theorems.hex_ba.hex_f5.Thm_AvramDividend_Classical_levy_indepIncrements_rightCont
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter AvramDividend.Classical
open scoped ENNReal NNReal
set_option autoImplicit false

theorem solution {Ω : Type} [mΩ : MeasurableSpace Ω] (P : Measure Ω)
    (F : Filtration ℝ≥0 mΩ) (X : SpectrallyNegativeLevy P F) :
    ∃ (Y : SpectrallyNegativeLevy P F.rightCont),
      Y.X=X.X ∧ Y.c=X.c ∧ Y.σ=X.σ ∧ Y.ν=X.ν := by
  let Y : SpectrallyNegativeLevy P F.rightCont :=
    { X with
      adapted := fun t => (X.adapted t).mono (F.le_rightCont t) le_rfl
      indepIncrements := fun s t hst =>
        AvramDividend.Classical.levy_indepIncrements_rightCont X s t hst }
  exact ⟨Y,rfl,rfl,rfl,rfl⟩
