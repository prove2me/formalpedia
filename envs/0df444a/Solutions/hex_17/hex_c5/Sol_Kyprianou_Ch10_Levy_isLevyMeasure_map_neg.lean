-- Prove2me | solution 1 for Kyprianou.Ch10.Levy.isLevyMeasure_map_neg
-- status  : ACCEPTED   (prove)
-- author  : @pageman
-- created : 2026-12-07T04:41:04.545605+00:00
-- url     : https://prove2.me/submissions/3ab72b10-1f16-4756-8bd1-edcef73eec41

import Definitions.hex_3a.hex_2b.Def_LeanLevy_Levy_LevyMeasure
import Mathlib

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal
set_option autoImplicit false

theorem solution
    (ν : Measure ℝ) (hν : ProbabilityTheory.IsLevyMeasure ν) :
    ProbabilityTheory.IsLevyMeasure (ν.map Neg.neg) := by
  have hmeas_int : Measurable (fun x : ℝ => ENNReal.ofReal (min 1 (x ^ 2))) := by
    apply ENNReal.measurable_ofReal.comp
    exact measurable_const.min (measurable_id'.pow_const 2)
  have hpre : Neg.neg ⁻¹' ({0} : Set ℝ) = {0} := by
    ext x
    simp only [Set.mem_preimage, Set.mem_singleton_iff]
    exact neg_eq_zero
  refine ⟨?_, ?_⟩
  · rw [Measure.map_apply measurable_neg (measurableSet_singleton 0), hpre]
    exact hν.1
  · have hmap : (∫⁻ x : ℝ, ENNReal.ofReal (min 1 (x ^ 2)) ∂(ν.map Neg.neg))
        = ∫⁻ x : ℝ, ENNReal.ofReal (min 1 (x ^ 2)) ∂ν := by
      rw [MeasureTheory.lintegral_map hmeas_int measurable_neg]
      apply lintegral_congr_ae
      filter_upwards with x
      rw [neg_sq]
    rw [hmap]
    exact hν.2
