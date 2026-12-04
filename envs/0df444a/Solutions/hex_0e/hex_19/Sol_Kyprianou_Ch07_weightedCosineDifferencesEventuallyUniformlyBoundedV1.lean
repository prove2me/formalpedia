-- Prove2me | solution 1 for Kyprianou.Ch07.weightedCosineDifferencesEventuallyUniformlyBoundedV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-03T19:51:13.589981+00:00
-- url     : https://prove2.me/submissions/1516c6a4-c571-4450-a730-95ffd130e748

import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Tactic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
open Filter Set MeasureTheory
open scoped Topology
set_option autoImplicit false

theorem solution
    (M : Measure ℝ) [IsProbabilityMeasure M] (g : ℝ → ℝ) (hg : Continuous g) (hIg : Integrable g)
    (hg0 : ∀ θ, 0 ≤ g θ)
    (ρ c q : ℝ) (hρ : 0 < ρ) (hc : 0 < c) (hq0 : 0 ≤ q) (hq : q < 1)
    (hNear : ∀ θ, |θ| < ρ → c*θ^2 ≤ 1-(charFun M θ).re)
    (hFar : ∀ θ, ρ ≤ |θ| → ‖charFun M θ‖ ≤ q)
    (hB : Integrable (fun θ => g θ*((1-charFun M θ)⁻¹).re))
    (r : ℕ → ℝ) (hr : ∀ n, 1/2 ≤ r n ∧ r n < 1) (hrt : Tendsto r atTop (𝓝 1)) :
    ∃ C : ℝ, ∀ y : ℝ, ∀ᶠ n : ℕ in atTop,
      (∫ θ, g θ * (1-Real.cos (θ*y))*((1-(r n:ℂ)*charFun M θ)⁻¹).re) ≤ C := by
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


  have quadraticGapControlsCompensatedAbelResolventV1 (z : ℂ) (c θ y r : ℝ)
      (hc : 0 < c) (hr : 1/2 ≤ r) (hr1 : r ≤ 1) (hgap : c*θ^2 ≤ 1-z.re) :
      |(1-Real.cos (θ*y))*((1-(r:ℂ)*z)⁻¹).re| ≤ y^2/c := by
    have hsafe : 0 ≤ 1-Real.cos (θ*y) := sub_nonneg.mpr (Real.cos_le_one _)
    by_cases hθ : θ = 0
    · subst θ; simp [div_nonneg (sq_nonneg _) hc.le]
    have hsq : 0 < θ^2 := sq_pos_of_ne_zero hθ
    have hden : (c*θ^2)/2 ≤ (1-(r:ℂ)*z).re := by
      simp only [Complex.sub_re,Complex.one_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
      have h1 := mul_le_mul_of_nonneg_left hgap (show 0 ≤ r by linarith)
      have h2 := mul_le_mul_of_nonneg_right hr (mul_nonneg hc.le hsq.le)
      linarith
    have hd : (c*θ^2)/2 ≤ ‖1-(r:ℂ)*z‖ := hden.trans (Complex.re_le_norm _)
    have hdpos : 0 < c*θ^2/2 := by positivity
    have hbound : |((1-(r:ℂ)*z)⁻¹).re| ≤ (c*θ^2/2)⁻¹ := by
      calc
        _ ≤ ‖(1-(r:ℂ)*z)⁻¹‖ := Complex.abs_re_le_norm _
        _ = _ := norm_inv _
        _ ≤ _ := inv_anti₀ hdpos hd
    have hcos : 1-Real.cos (θ*y) ≤ (θ*y)^2/2 := by linarith [Real.one_sub_sq_div_two_le_cos (x := θ*y)]
    rw [abs_mul,abs_of_nonneg hsafe]
    calc
      _ ≤ ((θ*y)^2/2)*(c*θ^2/2)⁻¹ := mul_le_mul hcos hbound (abs_nonneg _) (by positivity)
      _ = _ := by field_simp [hc.ne',hθ] <;> ring

  let R (θ : ℝ) := ((1-charFun M θ)⁻¹).re
  let J (y : ℝ) := ∫ θ, g θ*(1-Real.cos (θ*y))*R θ
  have hR0 (θ : ℝ) : 0 ≤ R θ := by
    dsimp [R]; rw [Complex.inv_re,Complex.sub_re,Complex.one_re]
    exact div_nonneg (sub_nonneg.mpr ((Complex.re_le_norm (charFun M θ)).trans (norm_charFun_le_one θ)))
      (Complex.normSq_nonneg _)
  refine ⟨(2*(∫ θ, g θ*R θ))+1,?_⟩
  intro y
  have hF (n : ℕ) : Measurable (fun θ : ℝ => g θ*(1-Real.cos (θ*y))*
        ((1-(r n:ℂ)*charFun M θ)⁻¹).re) := by
    have hW : Measurable (fun θ : ℝ => g θ*(1-Real.cos (θ*y))) := by fun_prop
    exact hW.mul (Complex.continuous_re.measurable.comp
      ((measurable_const.sub (measurable_const.mul measurable_charFun)).inv))
  let K := max (y^2/c) (2/(1-q))
  have hDom (n : ℕ) (θ : ℝ) : ‖g θ*(1-Real.cos (θ*y))*
        ((1-(r n:ℂ)*charFun M θ)⁻¹).re‖ ≤ K*g θ := by
    rw [mul_assoc,norm_mul,Real.norm_of_nonneg (hg0 θ),mul_comm K]
    apply mul_le_mul_of_nonneg_left _ (hg0 θ)
    by_cases h : |θ| < ρ
    · exact (quadraticGapControlsCompensatedAbelResolventV1 _ _ _ _ _ hc (hr n).1 (hr n).2.le
        (hNear θ h)).trans (le_max_left _ _)
    have hh := hFar θ (le_of_not_gt h)
    have hr0 : 0 ≤ r n := by linarith [(hr n).1]
    have hq' : r n*q ≤ q := mul_le_of_le_one_left hq0 (hr n).2.le
    have hD :=
      inverseDiscountedCharacteristicNormBoundV1 (charFun M θ) (r n) q hr0 hh (lt_of_le_of_lt hq' hq)
    have hAbs : ‖(1-(r n:ℂ)*charFun M θ)⁻¹‖ ≤ (1-q)⁻¹ :=
      hD.trans (inv_anti₀ (sub_pos.mpr hq) (sub_le_sub_left hq' 1))
    rw [norm_mul,Real.norm_of_nonneg (sub_nonneg.mpr (Real.cos_le_one _)),Real.norm_eq_abs]
    have hb := (Complex.abs_re_le_norm ((1-(r n:ℂ)*charFun M θ)⁻¹)).trans hAbs
    have hw : 1-Real.cos (θ*y) ≤ 2 := by linarith [Real.neg_one_le_cos (θ*y)]
    exact (mul_le_mul hw hb (abs_nonneg _) (by norm_num)).trans (by rw [← div_eq_mul_inv]; exact le_max_right _ _)
  have hP : ∀ᵐ θ : ℝ ∂volume, θ ≠ 0 := ae_iff.mpr (by simp)
  have hL : Tendsto (fun n => ∫ θ, g θ*(1-Real.cos (θ*y))*
       ((1-(r n:ℂ)*charFun M θ)⁻¹).re) atTop (𝓝 (J y)) := by
    apply tendsto_integral_of_dominated_convergence (fun θ => K*g θ)
    · exact fun n => (hF n).aestronglyMeasurable
    · exact hIg.const_mul K
    · exact fun n => Eventually.of_forall (hDom n)
    · filter_upwards [hP] with θ hθ
      have hne : (1:ℂ)-charFun M θ ≠ 0 := by
        intro he
        by_cases h : |θ| < ρ
        · have hh := hNear θ h
          have hp := mul_pos hc (sq_pos_of_ne_zero hθ)
          have hz := congrArg Complex.re he
          simp only [Complex.sub_re,Complex.one_re,Complex.zero_re] at hz
          linarith
        · have hz := hFar θ (le_of_not_gt h)
          have hz' : charFun M θ = 1 := (sub_eq_zero.mp he).symm
          rw [hz',norm_one] at hz
          exact hq.not_ge hz
      have hT : Tendsto (fun n => (1:ℂ)-(r n:ℂ)*charFun M θ) atTop (𝓝 (1-charFun M θ)) := by
        simpa using (tendsto_const_nhds (x := (1:ℂ))).sub
          ((Complex.continuous_ofReal.continuousAt.tendsto.comp hrt).mul_const (charFun M θ))
      exact (tendsto_const_nhds (x := g θ*(1-Real.cos (θ*y)))).mul
        (Complex.continuous_re.continuousAt.tendsto.comp (hT.inv₀ hne))
  have hJ : J y ≤ 2*(∫ θ, g θ*R θ) := by
    rw [← integral_const_mul]
    apply integral_mono_of_nonneg (Eventually.of_forall fun θ => by
      exact mul_nonneg (mul_nonneg (hg0 _) (sub_nonneg.mpr (Real.cos_le_one _))) (hR0 _))
      (hB.const_mul 2)
    exact Eventually.of_forall fun θ => by
      calc
        _ = (1-Real.cos (θ*y))*(g θ*R θ) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith [Real.neg_one_le_cos (θ*y)])
          (mul_nonneg (hg0 _) (hR0 _))
  exact (hL.eventually (eventually_lt_nhds (by linarith : J y < 2*(∫ θ, g θ*R θ)+1))).mono
    (fun _ h => h.le)

