-- Prove2me | solution 1 for Noba2021.Bridges.characteristicAtomDeficit
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T14:51:34.955217+00:00
-- url     : https://prove2.me/submissions/6bdad684-8096-4cb9-86ec-400e3f539fd2

import Mathlib
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal
set_option autoImplicit false

theorem solution (μ : Measure ℝ) [IsProbabilityMeasure μ] (ξ : ℝ) :
    1-(charFun μ ξ).re ≤ 2*(μ {z : ℝ | z ≠ 0}).toReal := by
  let f (z : ℝ) : ℂ := Complex.exp ((ξ:ℂ)*(z:ℂ)*Complex.I)
  have hc : Continuous f := by unfold f; fun_prop
  have he (z : ℝ) : (f z).re = Real.cos (ξ*z) := by
    simp [f,Complex.exp_re,Complex.mul_re,Complex.mul_im]
  have hi : Integrable f μ := by
    refine (integrable_const (1:ℝ)).mono' hc.measurable.aestronglyMeasurable ?_
    exact Eventually.of_forall (fun z => by
      change ‖Complex.exp ((ξ:ℂ)*(z:ℂ)*Complex.I)‖ ≤ 1
      simp [Complex.norm_exp,Complex.mul_re,Complex.mul_im])
  have hr : (charFun μ ξ).re = ∫ z, Real.cos (ξ*z) ∂μ := by
    rw [charFun_apply_real]
    have hh := integral_re hi
    change (∫ z, (f z).re ∂μ) = (∫ z, f z ∂μ).re at hh
    change (∫ z, f z ∂μ).re = _
    rw [← hh]
    exact integral_congr_ae (Eventually.of_forall he)
  have hico : Integrable (fun z : ℝ => Real.cos (ξ*z)) μ :=
    (Complex.reCLM.integrable_comp hi).congr (Eventually.of_forall he)
  let S := {z : ℝ | z ≠ 0}
  have hm : MeasurableSet S := (measurableSet_singleton (0:ℝ)).compl
  have hint : Integrable (S.indicator (fun _ => (2:ℝ))) μ :=
    (integrable_const _).indicator hm
  have hb (z : ℝ) : 1-Real.cos (ξ*z) ≤ S.indicator (fun _ => (2:ℝ)) z := by
    by_cases h : z = 0
    · simp [S,h]
    · have hS : z ∈ S := h
      rw [indicator_of_mem hS]
      linarith [Real.neg_one_le_cos (ξ*z)]
  have hh := integral_mono ((integrable_const (1:ℝ)).sub hico) hint hb
  change (∫ z, (1:ℝ)-Real.cos (ξ*z) ∂μ) ≤ _ at hh
  rw [integral_sub (integrable_const _) hico,integral_const,
    measureReal_def,measure_univ,ENNReal.toReal_one,one_smul,integral_indicator hm,setIntegral_const,smul_eq_mul] at hh
  rw [hr,mul_comm]
  exact hh
