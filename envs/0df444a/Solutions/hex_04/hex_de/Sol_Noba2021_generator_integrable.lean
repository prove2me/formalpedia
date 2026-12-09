-- Prove2me | solution 1 for Noba2021.generator_integrable
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T14:03:55.139214+00:00
-- url     : https://prove2.me/submissions/04f1c8b4-f55c-4131-8940-e81f18ff398f

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Theorems.hex_0d.hex_eb.Thm_Noba2021_Bridges_unitMomentImpliesLargeJumpMoment
import Theorems.hex_9d.hex_04.Thm_Noba2021_Bridges_generatorIntegrabilityOfLargeMoment
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Noba2021
open scoped NNReal ENNReal
set_option autoImplicit false

theorem solution {Ω : Type} [mΩ : MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (F : Filtration ℝ≥0 mΩ) (M : Model P F)
    (hM : Base M) (f d e : ℝ → ℝ) (h : Cline1 f d)
    (h2 : ¬ BV M → Cline2 f d e) :
    ∀ x > 0, Integrable (jumpIntegrand f d x) M.ν := by
  have hm := Noba2021.Bridges.unitMomentImpliesLargeJumpMoment P F M hM.2
  exact Noba2021.Bridges.generatorIntegrabilityOfLargeMoment M f d e h h2
    ⟨measurable_abs.aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal (Eventually.of_forall abs_nonneg)).mpr hm⟩
