-- Prove2me | solution 1 for Kyprianou.Ch07.localBoundaryReciprocalIntegrableAgainstSpectralWeightV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-03T20:16:14.384382+00:00
-- url     : https://prove2.me/submissions/04bfb5f4-edec-49ac-8452-7e7a60a61731

import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Tactic
open Filter Set MeasureTheory
open scoped Topology
set_option autoImplicit false

theorem solution
    (M : Measure ℝ) [IsProbabilityMeasure M] (g : ℝ → ℝ) (hg : Continuous g) (hgI : Integrable g)
    (hg0 : ∀ θ, 0 ≤ g θ)
    (ρ q : ℝ) (hρ : 0 < ρ) (hq0 : 0 ≤ q) (hq : q < 1)
    (hFar : ∀ θ, ρ ≤ |θ| → ‖charFun M θ‖ ≤ q)
    (hI : IntegrableOn (fun θ => ((1-charFun M θ)⁻¹).re) (Ioo (-ρ) ρ) volume) :
    Integrable (fun θ => g θ*((1-charFun M θ)⁻¹).re) := by
  have inverseDiscountedCharacteristicNormBoundV1 (z : ℂ) (r q : ℝ)
      (hr : 0 ≤ r) (hq : ‖z‖ ≤ q) (hq' : r*q < 1) :
      ‖(1-(r:ℂ)*z)⁻¹‖ ≤ (1-r*q)⁻¹ := by
    have h : (1-r*q) ≤ (1-(r:ℂ)*z).re := by
      simp only [Complex.sub_re,Complex.one_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
      have hz := mul_le_mul_of_nonneg_left ((Complex.re_le_norm z).trans hq) hr
      linarith
    rw [norm_inv]
    exact inv_anti₀ (sub_pos.mpr hq') (h.trans (Complex.re_le_norm _))

  have spatialFourierDiscountedReciprocalIntegrableV1
      (M : Measure ℝ) [IsProbabilityMeasure M] (g : ℝ → ℝ) (hg : Continuous g) (hIg : Integrable g)
      (r x : ℝ) (hr0 : 0 ≤ r) (hr : r < 1) :
      Integrable (fun θ : ℝ => Complex.exp ((θ*x:ℝ)*Complex.I)*(g θ:ℂ)*
        (1-(r:ℂ)*charFun M θ)⁻¹) := by
    refine (hIg.norm.const_mul (1-r)⁻¹).mono' ?_ ?_
    · have hG : Measurable (fun θ : ℝ => (1-(r:ℂ)*charFun M θ)⁻¹) :=
        (measurable_const.sub (measurable_const.mul measurable_charFun)).inv
      exact (((by fun_prop : Measurable (fun θ : ℝ => Complex.exp ((θ*x:ℝ)*Complex.I)*(g θ:ℂ)))).mul hG).aestronglyMeasurable
    exact Eventually.of_forall fun θ => by
      rw [norm_mul,norm_mul,Complex.norm_real]
      have hp : ‖Complex.exp ((θ*x:ℝ)*Complex.I)‖=1 := by simp [Complex.norm_exp]
      rw [hp,one_mul,mul_comm ((1-r)⁻¹)]
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
      exact (inverseDiscountedCharacteristicNormBoundV1 (charFun M θ) r 1 hr0 (norm_charFun_le_one _)
        (by simpa only [mul_one] using hr)).trans_eq (by simp)

  let S := Ioo (-ρ) ρ
  let R (θ : ℝ) := ((1-charFun M θ)⁻¹).re
  have hRm : Measurable R := Complex.continuous_re.measurable.comp ((measurable_const.sub measurable_charFun).inv)
  have hR0 (θ : ℝ) : 0 ≤ R θ := by
    dsimp only [R]; rw [Complex.inv_re,Complex.sub_re,Complex.one_re]
    exact div_nonneg (sub_nonneg.mpr ((Complex.re_le_norm (charFun M θ)).trans (norm_charFun_le_one θ)))
      (Complex.normSq_nonneg _)
  have hDis : Integrable (S.indicator R) := (integrable_indicator_iff (measurableSet_Ioo (a := -ρ))).2 hI
  have hNe : (Icc (-ρ) ρ).Nonempty := ⟨0,by simp [hρ.le]⟩
  obtain ⟨t,ht,hmax⟩ := isCompact_Icc.exists_isMaxOn hNe hg.continuousOn
  refine ((hDis.const_mul (g t)).add (hgI.const_mul (1-q)⁻¹)).mono'
    (hg.measurable.mul hRm).aestronglyMeasurable ?_
  refine Eventually.of_forall fun θ => ?_
  dsimp only [Pi.add_apply]
  rw [Real.norm_of_nonneg (mul_nonneg (hg0 _) (hR0 _))]
  by_cases hθ : θ ∈ S
  · rw [Set.indicator_of_mem hθ]
    calc
      _ ≤ g t*R θ := mul_le_mul_of_nonneg_right (hmax (Ioo_subset_Icc_self hθ)) (hR0 _)
      _ ≤ _ := le_add_of_nonneg_right (mul_nonneg (inv_nonneg.mpr (sub_nonneg.mpr hq.le)) (hg0 _))
  · rw [Set.indicator_of_notMem hθ,mul_zero,zero_add,mul_comm (1-q)⁻¹]
    have hf : ρ ≤ |θ| := le_of_not_gt fun h => hθ (abs_lt.mp h)
    have hh : R θ ≤ (1-q)⁻¹ := (Complex.re_le_norm ((1-charFun M θ)⁻¹)).trans (by
      simpa only [Complex.ofReal_one,one_mul] using
        inverseDiscountedCharacteristicNormBoundV1 (charFun M θ) 1 q zero_le_one (hFar θ hf)
          (by simpa only [one_mul] using hq))
    exact mul_le_mul_of_nonneg_left hh (hg0 _)

