-- Prove2me | solution 1 for herglotz_holonomy_estimate
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:25:18.006072+00:00
-- url     : https://prove2.me/submissions/85907e86-6eca-4489-93c0-1d030494eec4

module
public import Mathlib
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Theorems.hex_d3.hex_2d.Thm_star_coefAng
public import Theorems.hex_9e.hex_e4.Thm_holW_spec
public import Theorems.hex_73.hex_03.Thm_holW_mem_unitary
public import Theorems.hex_48.hex_cb.Thm_norm_apply_eq_of_mem_unitary
public import Theorems.hex_dd.hex_ce.Thm_hasFDerivAt_herglotzWave
public import Theorems.hex_85.hex_34.Thm_hasDerivAt_herglotzVec_comp
public import Theorems.hex_88.hex_e7.Thm_duhamel_inner_estimate
public import Theorems.hex_85.hex_ba.Thm_hasDerivAt_circleCurve
public import Theorems.hex_d0.hex_5f.Thm_coefAng_eq_shift

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace ComplexConjugate
open MeasureTheory Set Real Complex
variable (F : ℂ → ℂ) (k : ℝ)
theorem _root_.solution {U : Set ℂ} (hU : IsOpen U) (hF : DifferentiableOn ℂ F U)
    {r : ℝ} (hr : ∀ θ : ℝ, (r : ℂ) * exp (θ * I) ∈ U) (a : CircFun) :
    let γ : ℝ → ℂ := fun θ => F (r * exp (θ * I))
    let v := herglotzVec k a (γ 0)
    let Λ := ∫ θ in (0 : ℝ)..(2 * π), |k| / 2 * ‖dAng F r θ‖ * ‖herglotzWave k a (γ θ)‖
    ‖v - holV F k r v‖ ≤ Λ ∧
      -(∫ θ in (0 : ℝ)..(2 * π), -(I * k / 2) * conj (dAng F r θ) *
          herglotzWave k a (γ θ) * conj (herglotzVec k a (γ θ) 0)).im - Λ ^ 2 ≤
        (⟪v, holV F k r v⟫_ℂ).im := by
  intro γ v Λ
  have hγd : ∀ θ, HasDerivAt γ (dAng F r θ) θ := fun θ => hasDerivAt_circleCurve F hU hF (hr θ)
  have hγc : Continuous γ := continuous_iff_continuousAt.2 fun θ => (hγd θ).continuousAt
  have hdc : Continuous (dAng F r) := by
    have hdF : ContinuousOn (deriv F) U := (hF.deriv hU).continuousOn
    have hc : Continuous fun θ : ℝ => (r : ℂ) * exp (θ * I) := by fun_prop
    unfold dAng
    exact (continuous_const.mul (by fun_prop)).mul (hdF.comp_continuous hc hr)
  set W := holW F k r with hWdef
  obtain ⟨hW0, hWd⟩ := holW_spec k hU hF hr
  have hWu : ∀ θ ∈ Icc 0 (2 * π), W θ ∈ unitary (L2N →L[ℂ] L2N) := fun θ hθ =>
    holW_mem_unitary k hU hF hr hθ
  have hWc : ContinuousOn W (Icc 0 (2 * π)) := fun θ hθ => (hWd θ hθ).continuousWithinAt
  set f : ℝ → L2N := fun θ => herglotzVec k a (γ θ) with hfdef
  set h : ℝ → ℂ := fun θ => herglotzWave k a (γ θ) with hhdef
  set frc : ℝ → L2N := fun θ => (-(I * k / 2) * conj (dAng F r θ) * h θ) • e0 with hfrc
  have hfd : ∀ θ, HasDerivAt f (coefAng F k r θ (f θ) + frc θ) θ := by
    intro θ
    have h := hasDerivAt_herglotzVec_comp k a (hγd θ)
    refine (fun {f d₁ d₂ x} (e : d₁ = d₂) (h : HasDerivAt f d₂ x) =>
      (by subst e; exact h : HasDerivAt f d₁ x)) ?_ h
    rw [coefAng_eq_shift]
    simp only [hfrc, hhdef, hfdef, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
      smul_add, smul_smul, mul_assoc, add_assoc]
  have hfc : Continuous f := continuous_iff_continuousAt.2 fun θ => (hfd θ).continuousAt
  have hhc : Continuous h :=
    continuous_iff_continuousAt.2 fun θ =>
      ((hasFDerivAt_herglotzWave k a (γ θ)).continuousAt).comp (hγc.continuousAt)
  have hfrcc : Continuous frc := by
    simp only [hfrc]
    exact (((continuous_const.mul (Complex.continuous_conj.comp hdc)).mul hhc).smul
      continuous_const)
  letI : StarModule ℝ (L2N →L[ℂ] L2N) :=
    ⟨fun a T => by
      change star ((a : ℂ) • T) = (a : ℂ) • star T
      rw [star_smul]
      simp⟩
  set G : ℝ → L2N := fun θ => star (W θ) (f θ) with hGdef
  set G' : ℝ → L2N := fun θ => star (W θ) (frc θ) with hG'def
  have hstarc : ContinuousOn (fun θ => star (W θ)) (Icc 0 (2 * π)) :=
    by
      simpa only [starL'_apply] using
        (starL' ℝ (A := L2N →L[ℂ] L2N)).continuous.comp_continuousOn' hWc
  have hGc : ContinuousOn G (Icc 0 (2 * π)) := hstarc.clm_apply hfc.continuousOn
  have hG'c : ContinuousOn G' (Icc 0 (2 * π)) := hstarc.clm_apply hfrcc.continuousOn
  have hGd : ∀ θ ∈ Ioo 0 (2 * π), HasDerivAt G (G' θ) θ := by
    intro θ hθ
    have hWθ : HasDerivAt W (coefAng F k r θ * W θ) θ :=
      (hWd θ (Ioo_subset_Icc_self hθ)).hasDerivAt (Icc_mem_nhds hθ.1 hθ.2)
    have hS : HasDerivAt (fun t => star (W t)) (star (coefAng F k r θ * W θ)) θ :=
      (starL' ℝ (A := L2N →L[ℂ] L2N)).hasFDerivAt.comp_hasDerivAt θ hWθ
    have hS' : HasDerivAt (fun t => (star (W t)).restrictScalars ℝ)
        ((star (coefAng F k r θ * W θ)).restrictScalars ℝ) θ :=
      (ContinuousLinearMap.restrictScalarsL ℂ L2N L2N ℝ ℝ).hasFDerivAt.comp_hasDerivAt θ hS
    have h := hS'.clm_apply (hfd θ)
    refine (fun {f₁ f₂ d₁ d₂ x} (ef : f₁ = f₂) (ed : d₁ = d₂) (h : HasDerivAt f₂ d₂ x) =>
      (by subst ef; subst ed; exact h : HasDerivAt f₁ d₁ x)) ?_ ?_ h
    · simpa only [hGdef, ContinuousLinearMap.coe_restrictScalars']
    · rw [hG'def]
      change star (W θ) (frc θ) = _
      simp only [ContinuousLinearMap.coe_restrictScalars', star_mul, star_coefAng,
        mul_apply_eq_comp, map_add, map_neg, neg_one_smul, neg_apply]
      abel
  obtain ⟨hA, hB⟩ := duhamel_inner_estimate (b := 2 * π) (by positivity) hGc hG'c hGd
  -- identifications
  have hV : holV F k r = W (2 * π) := rfl
  have hVu : holV F k r ∈ unitary (L2N →L[ℂ] L2N) := hWu _ ⟨by positivity, le_rfl⟩
  have hG0 : G 0 = v := by
    simp only [hGdef, hfdef]
    rw [hWdef, hW0, star_one]
    rfl
  have hf2π : f (2 * π) = v := by
    simp only [hfdef, v, γ]
    congr 3
    push_cast
    rw [Complex.exp_two_pi_mul_I, zero_mul, Complex.exp_zero]
  have hG2π : G (2 * π) = star (holV F k r) v := by
    simp only [hGdef, hV]; rw [hf2π]
  have hstar_norm : ∀ θ ∈ Icc 0 (2 * π), ∀ x : L2N, ‖star (W θ) x‖ = ‖x‖ := fun θ hθ x =>
    norm_apply_eq_of_mem_unitary (Unitary.star_mem (hWu θ hθ)) x
  have he0 : ‖e0‖ = 1 := by simp [e0]
  have hnormG' : ∀ θ ∈ Icc 0 (2 * π), ‖G' θ‖ = |k| / 2 * ‖dAng F r θ‖ * ‖h θ‖ := by
    intro θ hθ
    rw [hG'def]
    simp only
    rw [hstar_norm θ hθ, hfrc]
    simp only [norm_smul, he0, mul_one, norm_mul, norm_neg, Complex.norm_conj, norm_div,
      Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_ofNat]
  have hΛ : ∫ θ in (0 : ℝ)..(2 * π), ‖G' θ‖ = Λ := by
    refine intervalIntegral.integral_congr fun θ hθ => ?_
    rw [uIcc_of_le (by positivity)] at hθ
    exact hnormG' θ hθ
  have hinner : ∀ θ ∈ Icc 0 (2 * π), ⟪G θ, G' θ⟫_ℂ =
      -(I * k / 2) * conj (dAng F r θ) * h θ * conj (f θ 0) := by
    intro θ hθ
    rw [hGdef, hG'def]
    simp only
    rw [← ContinuousLinearMap.adjoint_inner_left, ← ContinuousLinearMap.star_eq_adjoint, star_star,
      ← ContinuousLinearMap.mul_apply, Unitary.mul_star_self_of_mem (hWu θ hθ),
      ContinuousLinearMap.one_apply, hfrc]
    simp only
    rw [inner_smul_right, e0, lp.inner_single_right]
    simp
  have hI : ∫ θ in (0 : ℝ)..(2 * π), ⟪G θ, G' θ⟫_ℂ = ∫ θ in (0 : ℝ)..(2 * π),
      -(I * k / 2) * conj (dAng F r θ) * h θ * conj (f θ 0) := by
    refine intervalIntegral.integral_congr fun θ hθ => ?_
    rw [uIcc_of_le (by positivity)] at hθ
    exact hinner θ hθ
  rw [hΛ, hG0, hG2π] at hA
  rw [hΛ, hG0, hG2π, hI] at hB
  constructor
  · have : v - holV F k r v = holV F k r (star (holV F k r) v - v) := by
      rw [map_sub, ← ContinuousLinearMap.mul_apply, Unitary.mul_star_self_of_mem hVu,
        ContinuousLinearMap.one_apply]
    rw [this, norm_apply_eq_of_mem_unitary hVu]
    exact hA
  · have h1 : (⟪v, holV F k r v⟫_ℂ).im = -(⟪v, star (holV F k r) v⟫_ℂ).im := by
      rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right,
        ← inner_conj_symm, Complex.conj_im]
    rw [h1]
    have := (abs_le.1 hB).2
    simp only [hfdef] at this ⊢
    linarith
