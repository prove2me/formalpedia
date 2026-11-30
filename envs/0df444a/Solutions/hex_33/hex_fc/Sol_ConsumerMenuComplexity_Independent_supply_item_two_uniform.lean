-- Prove2me | solution 1 for ConsumerMenuComplexity.Independent.supply_item_two_uniform
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T04:04:16.662772+00:00
-- url     : https://prove2.me/submissions/3b1f5ec5-3117-4721-87af-9a5118d9bb19

import Mathlib
import Definitions.hex_cf.hex_58.Def_ConsumerMenuComplexity_Independent_Basics
open MeasureTheory
open scoped NNReal ENNReal

open ConsumerMenuComplexity.Independent ConsumerMenuComplexity.Independent.Basics

theorem solution (D₁ : Measure ℝ≥0) [IsProbabilityMeasure D₁]
    (M : Mechanism) (hM : Admissible M) :
    Integrable (fun a : ℝ≥0 => utility M (typeAt a 1) - utility M (typeAt a 0)) D₁ ∧
    supply (productLaw D₁ uniformLaw) M 1 =
      ∫ a, (utility M (typeAt a 1) - utility M (typeAt a 0)) ∂D₁ := by
  have := uniformLaw_isProb
  have hmt : ∀ a : ℝ≥0, Measurable (fun b : ℝ≥0 => typeAt a b) := fun a =>
    measurable_typeAt.comp (measurable_const.prodMk measurable_id)
  have hmt' : ∀ b : ℝ≥0, Measurable (fun a : ℝ≥0 => typeAt a b) := fun b =>
    measurable_typeAt.comp (measurable_id.prodMk measurable_const)
  constructor
  · refine (integrable_const (1:ℝ)).mono' ?_ (Filter.Eventually.of_forall (fun a => ?_))
    · exact (((measurable_utility hM).comp (hmt' 1)).sub
        ((measurable_utility hM).comp (hmt' 0))).aestronglyMeasurable
    · rw [Real.norm_eq_abs]
      simpa using utility_lip1 hM a 0 1
  · unfold supply
    rw [integral_productLaw _ _ _ (measurable_q hM 1).aestronglyMeasurable]
    have hqm : Measurable (fun p : ℝ≥0 × ℝ≥0 => M.q (typeAt p.1 p.2) 1) :=
      (measurable_q hM 1).comp measurable_typeAt
    rw [integral_prod _ ((integrable_const (1:ℝ)).mono' hqm.aestronglyMeasurable
      (Filter.Eventually.of_forall (fun p => by
        rw [Real.norm_eq_abs, abs_of_nonneg (q_nonneg hM _ _)]; exact q_le_one hM _ _)))]
    refine integral_congr_ae (Filter.Eventually.of_forall (fun a => ?_))
    simp only
    rw [integral_uniformLaw (fun y => M.q (typeAt a y) 1) ((measurable_q hM 1).comp (hmt a))]
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one]
    rw [(line1_integral hM a le_rfl zero_le_one).2]
    simp
