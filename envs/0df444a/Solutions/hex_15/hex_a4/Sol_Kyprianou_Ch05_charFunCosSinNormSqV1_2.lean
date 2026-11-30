-- Prove2me | solution 2 for Kyprianou.Ch05.charFunCosSinNormSqV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-27T21:07:12.61402+00:00
-- url     : https://prove2.me/submissions/91e532d8-a6b2-43c8-bcd7-9e138562bb39

import Mathlib
open MeasureTheory ProbabilityTheory Filter Set Function Topology
open scoped NNReal ENNReal BigOperators
set_option autoImplicit false

/-- Squared characteristic function norm as squared cosine and sine means. -/
theorem solution
    (μ : Measure ℝ) [IsFiniteMeasure μ] (u : ℝ) :
    (∫ z, Real.cos (u * z) ∂μ)^2 +
      (∫ z, Real.sin (u * z) ∂μ)^2 = ‖charFun μ u‖^2 := by
  have hInt : Integrable (fun z : ℝ => Complex.exp (u * z * Complex.I)) μ := by
    refine Integrable.of_bound ?_ 1 ?_
    · exact (by fun_prop : Continuous (fun z : ℝ => Complex.exp (u * z * Complex.I))).aestronglyMeasurable
    · filter_upwards with z
      simp only [← Complex.ofReal_mul, Complex.norm_exp_ofReal_mul_I, le_refl]
  have hc : (∫ z, Real.cos (u * z) ∂μ) = (charFun μ u).re := by
    rw [MeasureTheory.charFun_apply_real]
    change _ = RCLike.re (K := ℂ) (∫ z : ℝ, Complex.exp (u*z*Complex.I) ∂μ)
    rw [← integral_re hInt]
    apply integral_congr_ae
    filter_upwards with z
    change Real.cos (u*z) = (Complex.exp (u*z*Complex.I)).re
    simp only [← Complex.ofReal_mul, Complex.exp_ofReal_mul_I_re]
  have hs : (∫ z, Real.sin (u * z) ∂μ) = (charFun μ u).im := by
    rw [MeasureTheory.charFun_apply_real]
    change _ = RCLike.im (K := ℂ) (∫ z : ℝ, Complex.exp (u*z*Complex.I) ∂μ)
    rw [← integral_im hInt]
    apply integral_congr_ae
    filter_upwards with z
    change Real.sin (u*z) = (Complex.exp (u*z*Complex.I)).im
    simp only [← Complex.ofReal_mul, Complex.exp_ofReal_mul_I_im]
  rw [hc, hs, Complex.sq_norm, Complex.normSq_apply]
  ring

