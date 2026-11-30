-- Prove2me | solution 1 for Kyprianou.Ch05.exponentialCosineJensenV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-27T20:39:07.517913+00:00
-- url     : https://prove2.me/submissions/7914cba5-5c6d-4726-8f87-7a96eaa8c9d0

import Mathlib
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
open MeasureTheory ProbabilityTheory Filter Set Function Topology
open scoped NNReal ENNReal BigOperators
set_option autoImplicit false

/-- Jensen inequality for the cosine-deficit exponential. -/
theorem solution
    (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (a : ℝ) (ha : 0 ≤ a) (u : ℝ) :
    Real.exp (-a * (∫ z, 1 - Real.cos (u * z) ∂μ)) ≤
      ∫ z, Real.exp (-a * (1 - Real.cos (u * z))) ∂μ := by
  have hF : Integrable (fun z : ℝ => 1 - Real.cos (u * z)) μ := by
    refine Integrable.of_bound (by fun_prop) 2 ?_
    filter_upwards with z
    rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr (Real.cos_le_one _))]
    linarith [Real.neg_one_le_cos (u * z)]
  have hG : Integrable (fun z : ℝ => -a * (1 - Real.cos (u * z))) μ := hF.const_mul _
  have hE : Integrable (Real.exp ∘ fun z : ℝ => -a * (1 - Real.cos (u * z))) μ := by
    refine Integrable.of_bound (by fun_prop) 1 ?_
    filter_upwards with z
    simp only [Function.comp_apply, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact (Real.exp_le_exp.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ha)
      (sub_nonneg.mpr (Real.cos_le_one _)))).trans_eq Real.exp_zero
  have h := ConvexOn.map_integral_le convexOn_exp Real.continuous_exp.continuousOn
    isClosed_univ (Eventually.of_forall fun _ => mem_univ _) hG hE
  rw [integral_const_mul] at h
  exact h

