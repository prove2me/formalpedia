-- Prove2me | solution 1 for Arxiv1706_02824.eq27_coherent_state_far_field
-- status  : ACCEPTED   (prove)
-- author  : @fl-39
-- created : 2026-12-02T16:07:12.27072+00:00
-- url     : https://prove2.me/submissions/311889ba-6b65-43a9-bb3f-c389f7435a91

import Mathlib
import Definitions.hex_d6.hex_df.Def_Arxiv1706_02824_Basic
import Theorems.hex_f9.hex_dd.Thm_Arxiv1706_02824_eq25_coherent_state_autocovariance

open MeasureTheory ProbabilityTheory Filter Topology Real
open scoped ComplexConjugate

open Arxiv1706_02824

private lemma norm_exp_I_mul_real (r : ℝ) : ‖Complex.exp (Complex.I * (r : ℂ))‖ = 1 := by
  rw [mul_comm, Complex.norm_exp_ofReal_mul_I]

private lemma norm_sq_fresnel_far_field (lam : ℝ) (hlam : 0 < lam)
    (u0 : ℝ → ℂ) (hu0 : Integrable u0) (ξ : ℝ) :
    Tendsto (fun R : ℝ => (lam * R) * ‖fresnelProp lam R u0 (lam * R * ξ)‖ ^ 2)
      atTop (𝓝 (‖ft u0 ξ‖ ^ 2)) := by
  let F : ℝ → ℝ → ℂ := fun R x' =>
    Complex.exp (Complex.I * ((π * x' ^ 2 / (lam * R) : ℝ) : ℂ)) *
      (Complex.exp (-(2 * π * Complex.I * ((ξ * x' : ℝ) : ℂ))) * u0 x')
  have h_eq : ∀ᶠ R : ℝ in atTop,
      (lam * R) * ‖fresnelProp lam R u0 (lam * R * ξ)‖ ^ 2 = ‖∫ x', F R x'‖ ^ 2 := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
    have hlamR : 0 < lam * R := mul_pos hlam hR
    have hlamR_ne : lam * R ≠ 0 := ne_of_gt hlamR
    have hint_eq : ∀ x' : ℝ,
        Complex.exp (Complex.I * ((π / (lam * R) * (lam * R * ξ - x') ^ 2 : ℝ) : ℂ)) * u0 x' =
          Complex.exp (Complex.I * ((π * lam * R * ξ ^ 2 : ℝ) : ℂ)) * F R x' := by
      intro x'
      dsimp only [F]
      rw [← mul_assoc, ← mul_assoc, ← Complex.exp_add, ← Complex.exp_add]
      congr 2
      have hlam_ne : (lam : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hlam.ne'
      have hR_ne : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR.ne'
      push_cast
      field_simp [hlam_ne, hR_ne]
      ring
    unfold fresnelProp
    simp_rw [hint_eq]
    rw [integral_const_mul, norm_mul, norm_mul, norm_div, norm_mul, norm_exp_I_mul_real,
      norm_exp_I_mul_real, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg _), one_mul]
    rw [mul_pow, div_pow, one_pow, Real.sq_sqrt hlamR.le]
    field_simp [hlamR_ne]
  have hF_meas : ∀ᶠ R : ℝ in atTop, AEStronglyMeasurable (F R) volume := by
    refine Eventually.of_forall fun R => ?_
    have hc1 : Continuous (fun x' : ℝ =>
        Complex.exp (Complex.I * ((π * x' ^ 2 / (lam * R) : ℝ) : ℂ))) := by
      fun_prop
    have hc2 : Continuous (fun x' : ℝ =>
        Complex.exp (-(2 * π * Complex.I * ((ξ * x' : ℝ) : ℂ)))) := by
      fun_prop
    exact hc1.aestronglyMeasurable.mul (hc2.aestronglyMeasurable.mul hu0.aestronglyMeasurable)
  have hF_bound : ∀ᶠ R : ℝ in atTop, ∀ᵐ x' ∂volume, ‖F R x'‖ ≤ ‖u0 x'‖ := by
    refine Eventually.of_forall fun R => Eventually.of_forall fun x' => ?_
    dsimp only [F]
    rw [norm_mul, norm_mul, norm_exp_I_mul_real, one_mul]
    have hnorm2 : ‖Complex.exp (-(2 * π * Complex.I * ((ξ * x' : ℝ) : ℂ)))‖ = 1 := by
      have hrew : -(2 * π * Complex.I * ((ξ * x' : ℝ) : ℂ)) =
          ((-(2 * π * (ξ * x')) : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      rw [hrew, Complex.norm_exp_ofReal_mul_I]
    rw [hnorm2, one_mul]
  have hF_lim : ∀ᵐ x' ∂volume,
      Tendsto (fun R : ℝ => F R x') atTop
        (𝓝 (Complex.exp (-(2 * π * Complex.I * ((ξ * x' : ℝ) : ℂ))) * u0 x')) := by
    refine Eventually.of_forall fun x' => ?_
    have hdiv : Tendsto (fun R : ℝ => π * x' ^ 2 / (lam * R)) atTop (𝓝 0) := by
      have hmul : Tendsto (fun R : ℝ => lam * R) atTop atTop :=
        Tendsto.const_mul_atTop hlam tendsto_id
      exact tendsto_const_nhds.div_atTop hmul
    have hexp : Tendsto (fun R : ℝ =>
        Complex.exp (Complex.I * ((π * x' ^ 2 / (lam * R) : ℝ) : ℂ))) atTop (𝓝 1) := by
      have h1 : Tendsto (fun R : ℝ => Complex.I * ((π * x' ^ 2 / (lam * R) : ℝ) : ℂ))
          atTop (𝓝 (Complex.I * ((0 : ℝ) : ℂ))) :=
        tendsto_const_nhds.mul (Complex.continuous_ofReal.continuousAt.tendsto.comp hdiv)
      have h2 := Complex.continuous_exp.continuousAt.tendsto.comp h1
      simpa [Function.comp_def] using h2
    have hmul := hexp.mul (tendsto_const_nhds (x := Complex.exp (-(2 * π * Complex.I * ((ξ * x' : ℝ) : ℂ))) * u0 x'))
    simpa [F] using hmul
  have hint_lim : Tendsto (fun R : ℝ => ∫ x', F R x') atTop (𝓝 (ft u0 ξ)) :=
    tendsto_integral_filter_of_dominated_convergence (fun x' => ‖u0 x'‖)
      hF_meas hF_bound hu0.norm hF_lim
  have hnorm_sq : Tendsto (fun R : ℝ => ‖∫ x', F R x'‖ ^ 2) atTop (𝓝 (‖ft u0 ξ‖ ^ 2)) :=
    (hint_lim.norm).pow 2
  exact hnorm_sq.congr' (h_eq.mono fun R hR => hR.symm)

theorem solution (hbar ω : ℝ) (hhbar : 0 < hbar) (hω : 0 < ω)
    (u0 : ℝ → ℂ) (hnorm : ∫ y : ℝ, ‖u0 y‖ ^ 2 = 1) (α : ℂ) (c : ℝ) (hc : 0 < c)
    (hu0 : Integrable u0) (ξ1 ξ2 : ℝ) :
    Tendsto (fun R : ℝ => (((2 * π * c / ω * R) ^ 2 : ℝ) : ℂ) *
        cohIntensityAutocov hbar ω (fresnelProp (2 * π * c / ω) R u0) α
          (2 * π * c / ω * R * ξ1) (2 * π * c / ω * R * ξ2)) atTop
      (𝓝 (((hbar * ω / 2) ^ 2 * ‖α‖ ^ 2 * ‖ft u0 ξ1‖ ^ 2 * ‖ft u0 ξ2‖ ^ 2 : ℝ) : ℂ)) := by
  set lam : ℝ := 2 * π * c / ω
  have hlam : 0 < lam := by positivity
  have h1 := norm_sq_fresnel_far_field lam hlam u0 hu0 ξ1
  have h2 := norm_sq_fresnel_far_field lam hlam u0 hu0 ξ2
  have hreal : Tendsto (fun R : ℝ =>
      (hbar * ω / 2) ^ 2 * ‖α‖ ^ 2 *
        ((lam * R) * ‖fresnelProp lam R u0 (lam * R * ξ1)‖ ^ 2) *
        ((lam * R) * ‖fresnelProp lam R u0 (lam * R * ξ2)‖ ^ 2))
      atTop (𝓝 ((hbar * ω / 2) ^ 2 * ‖α‖ ^ 2 * ‖ft u0 ξ1‖ ^ 2 * ‖ft u0 ξ2‖ ^ 2)) := by
    have hprod := (tendsto_const_nhds (x := (hbar * ω / 2) ^ 2 * ‖α‖ ^ 2)).mul h1
    exact hprod.mul h2
  have hcomplex := (Complex.continuous_ofReal.tendsto _).comp hreal
  refine hcomplex.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
  have h25 := (eq25_coherent_state_autocovariance hbar ω hhbar hω u0 hnorm α c R hc hR
    (lam * R * ξ1) (lam * R * ξ2)).2
  dsimp only [Function.comp_apply]
  rw [h25]
  push_cast
  ring
