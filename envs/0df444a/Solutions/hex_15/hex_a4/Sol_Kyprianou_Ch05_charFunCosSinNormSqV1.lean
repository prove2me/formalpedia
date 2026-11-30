-- Prove2me | solution 1 for Kyprianou.Ch05.charFunCosSinNormSqV1
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-11-27T21:06:36.145988+00:00
-- url     : https://prove2.me/submissions/905d6fec-cad0-4629-99ee-6fbfdcd0ca21

import Mathlib
import Definitions.hex_80.hex_55.Def_LeanLevy_Levy_LevyKhintchine
import Definitions.hex_87.hex_70.Def_Kyprianou_Ch01_LevyTripletExponent
open MeasureTheory ProbabilityTheory Filter Set Function Topology
open scoped NNReal ENNReal BigOperators
set_option autoImplicit false

theorem solution
    (μ : Measure ℝ) [IsFiniteMeasure μ] (u : ℝ) :
    (∫ z, Real.cos (u * z) ∂μ)^2 +
      (∫ z, Real.sin (u * z) ∂μ)^2 = ‖charFun μ u‖^2 := by
  have hcast : ∀ x : ℝ, (u : ℂ) * (x : ℂ) * Complex.I = ((u * x : ℝ) : ℂ) * Complex.I := by
    intro x; push_cast; ring
  have hint : Integrable (fun x : ℝ => Complex.exp ((u : ℂ) * (x : ℂ) * Complex.I)) μ := by
    refine (integrable_const (1:ℝ)).mono' ?_ ?_
    · exact (by fun_prop : Continuous fun x : ℝ => Complex.exp ((u : ℂ) * (x : ℂ) * Complex.I)).aestronglyMeasurable
    · refine Filter.Eventually.of_forall (fun x => ?_)
      rw [hcast, Complex.norm_exp_ofReal_mul_I]
  have hre : ∫ z, Real.cos (u * z) ∂μ = (charFun μ u).re := by
    rw [charFun_apply_real]
    have := integral_re hint
    simp only [RCLike.re_to_complex] at this
    rw [← this]
    congr 1; funext z
    rw [hcast, Complex.exp_ofReal_mul_I_re]
  have him : ∫ z, Real.sin (u * z) ∂μ = (charFun μ u).im := by
    rw [charFun_apply_real]
    have := integral_im hint
    simp only [RCLike.im_to_complex] at this
    rw [← this]
    congr 1; funext z
    rw [hcast, Complex.exp_ofReal_mul_I_im]
  rw [hre, him, Complex.sq_norm, Complex.normSq_apply]; ring
