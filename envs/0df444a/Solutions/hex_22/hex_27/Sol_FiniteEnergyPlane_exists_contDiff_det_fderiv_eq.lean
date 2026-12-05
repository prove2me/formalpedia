-- Prove2me | solution 1 for FiniteEnergyPlane.exists_contDiff_det_fderiv_eq
-- status  : ACCEPTED   (prove)
-- author  : @Mazecto
-- created : 2026-12-05T00:13:24.840485+00:00
-- url     : https://prove2.me/submissions/9f5314e3-8951-4da9-9aa6-ce997db5cc7e

import Mathlib
import Theorems.hex_0f.hex_4c.Thm_ContWeatherall_contDiff_parametric_intervalIntegral



/-! Plumbing for real-linear maps of `ℂ`: coordinates, determinant, and the area form. -/
namespace FiniteEnergyPlane

theorem lrc_coord_apply (A : ℂ →L[ℝ] ℂ) (w : ℂ) : A w = w.re • A 1 + w.im • A Complex.I := by
  have hw : w = w.re • (1 : ℂ) + w.im • Complex.I := by apply Complex.ext <;> simp
  conv_lhs => rw [hw]
  rw [map_add, map_smul, map_smul]

theorem lrc_coord_det (A : ℂ →L[ℝ] ℂ) : LinearMap.det (A : ℂ →ₗ[ℝ] ℂ) =
    (A 1).re * (A Complex.I).im - (A Complex.I).re * (A 1).im := by
  rw [← LinearMap.det_toMatrix Complex.basisOneI, Matrix.det_fin_two]
  simp [LinearMap.toMatrix_apply, Complex.coe_basisOneI_repr, Complex.coe_basisOneI]

theorem lrc_area_map_map (A : ℂ →L[ℝ] ℂ) (x u : ℂ) :
    (starRingEnd ℂ (A x) * A u).im = LinearMap.det (A : ℂ →ₗ[ℝ] ℂ) * (starRingEnd ℂ x * u).im := by
  rw [lrc_coord_det, lrc_coord_apply A x, lrc_coord_apply A u]
  simp only [Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.add_re, Complex.add_im,
    Complex.real_smul, Complex.ofReal_re, Complex.ofReal_im, Complex.mul_re]
  ring

theorem lrc_area_smul_left (k : ℝ) (x u : ℂ) :
    (starRingEnd ℂ (k • x) * u).im = k * (starRingEnd ℂ x * u).im := by
  simp only [Complex.real_smul, map_mul, Complex.conj_ofReal, Complex.mul_im, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, Complex.conj_re, Complex.conj_im]
  ring

theorem lrc_area_sub_left (x y u : ℂ) :
    (starRingEnd ℂ (x - y) * u).im = (starRingEnd ℂ x * u).im - (starRingEnd ℂ y * u).im := by
  rw [map_sub, sub_mul, Complex.sub_im]

/-- The area form is nondegenerate. -/
theorem lrc_eq_zero_of_area (z : ℂ) (h1 : (starRingEnd ℂ z * 1).im = 0)
    (hI : (starRingEnd ℂ z * Complex.I).im = 0) : z = 0 := by
  simp only [Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.one_re, Complex.one_im,
    Complex.I_re, Complex.I_im] at h1 hI
  apply Complex.ext <;> simp <;> linarith

theorem lrc_coord_trace (A : ℂ →L[ℝ] ℂ) : LinearMap.trace ℝ ℂ (A : ℂ →ₗ[ℝ] ℂ) =
    (A 1).re + (A Complex.I).im := by
  rw [LinearMap.trace_eq_matrix_trace ℝ Complex.basisOneI, Matrix.trace_fin_two]
  simp [LinearMap.toMatrix_apply, Complex.coe_basisOneI_repr, Complex.coe_basisOneI]

theorem lrc_area_trace (A : ℂ →L[ℝ] ℂ) (x y : ℂ) :
    (starRingEnd ℂ (A x) * y).im - (starRingEnd ℂ (A y) * x).im =
      LinearMap.trace ℝ ℂ (A : ℂ →ₗ[ℝ] ℂ) * (starRingEnd ℂ x * y).im := by
  rw [lrc_coord_trace, lrc_coord_apply A x, lrc_coord_apply A y]
  simp only [Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.add_re, Complex.add_im,
    Complex.real_smul, Complex.ofReal_re, Complex.ofReal_im, Complex.mul_re]
  ring

end FiniteEnergyPlane

namespace FiniteEnergyPlane

open scoped ContDiff

theorem exists_contDiff_det_fderiv_eq_aux (f : ℂ → ℝ) (hf : ContDiff ℝ ∞ f) (z₀ : ℂ) :
    ∃ ψ : ℂ → ℂ, ContDiff ℝ ∞ ψ ∧ ψ z₀ = 0 ∧
      ∀ z, LinearMap.det (fderiv ℝ ψ z : ℂ →ₗ[ℝ] ℂ) = f z := by
  obtain ⟨t₀, ht₀⟩ : ∃ t₀ : ℝ, t₀ = z₀.im := ⟨_, rfl⟩
  let pt : ℝ → ℝ → ℂ := fun s τ => (s : ℂ) + (τ : ℂ) * Complex.I
  have hpt_re : ∀ s τ, (pt s τ).re = s := fun s τ => by simp [pt]
  have hpt_im : ∀ s τ, (pt s τ).im = τ := fun s τ => by simp [pt]
  let F : ℂ → ℝ := fun z =>
    ∫ u in (0 : ℝ)..1, (z.im - t₀) * f (pt z.re (t₀ + (z.im - t₀) * u))
  have hF : ContDiff ℝ ∞ F := by
    have him : ContDiff ℝ ∞ (fun p : ℂ × ℝ => p.1.im) := Complex.imCLM.contDiff.comp contDiff_fst
    have hre : ContDiff ℝ ∞ (fun p : ℂ × ℝ => p.1.re) := Complex.reCLM.contDiff.comp contDiff_fst
    have hp : ContDiff ℝ ∞ (fun p : ℂ × ℝ => pt p.1.re (t₀ + (p.1.im - t₀) * p.2)) :=
      (Complex.ofRealCLM.contDiff.comp hre).add
        ((Complex.ofRealCLM.contDiff.comp
          (contDiff_const.add ((him.sub contDiff_const).mul contDiff_snd))).mul contDiff_const)
    exact ContWeatherall.contDiff_parametric_intervalIntegral
      (f := fun (z : ℂ) (u : ℝ) => (z.im - t₀) * f (pt z.re (t₀ + (z.im - t₀) * u)))
      ((him.sub contDiff_const).mul (hf.comp hp)) 0 1
  have hFeq : ∀ z, F z = ∫ τ in t₀..z.im, f (pt z.re τ) := by
    intro z
    simp only [F]
    rw [intervalIntegral.integral_const_mul]
    have := intervalIntegral.smul_integral_comp_add_mul (a := 0) (b := 1)
      (fun τ => f (pt z.re τ)) (z.im - t₀) t₀
    simp only [smul_eq_mul, mul_zero, add_zero, mul_one, add_sub_cancel] at this
    exact this
  have hFt : ∀ z, fderiv ℝ F z Complex.I = f z := by
    intro z
    have h1 : HasDerivAt (fun h : ℝ => z + h • Complex.I) Complex.I 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const Complex.I).const_add z
    have hline : HasDerivAt (fun h : ℝ => F (z + h • Complex.I)) (fderiv ℝ F z Complex.I) 0 := by
      have h2 : HasFDerivAt F (fderiv ℝ F z) (z + (0 : ℝ) • Complex.I) := by
        simpa using (hF.differentiable (by simp) z).hasFDerivAt
      exact h2.comp_hasDerivAt 0 h1
    have hline2 : HasDerivAt (fun h : ℝ => F (z + h • Complex.I)) (f z) 0 := by
      have hfun : (fun h : ℝ => F (z + h • Complex.I)) =
          fun h => ∫ τ in t₀..(z.im + h), f (pt z.re τ) := by
        funext h; rw [hFeq]; simp
      rw [hfun]
      have hc : Continuous (fun τ => f (pt z.re τ)) :=
        hf.continuous.comp (continuous_const.add
          ((Complex.continuous_ofReal.comp continuous_id).mul continuous_const))
      have h3 := (hc.integral_hasStrictDerivAt t₀ (z.im + 0)).hasDerivAt
      have h4 : HasDerivAt (fun h : ℝ => z.im + h) 1 0 := (hasDerivAt_id 0).const_add _
      have h5 := h3.comp 0 h4
      have hpz : pt z.re z.im = z := by apply Complex.ext <;> simp [pt]
      simpa [hpz, Function.comp_def] using h5
    exact hline.unique hline2
  let ψ : ℂ → ℂ := fun z => ((z.re - z₀.re : ℝ) : ℂ) + ((F z : ℝ) : ℂ) * Complex.I
  have hψ : ContDiff ℝ ∞ ψ :=
    (Complex.ofRealCLM.contDiff.comp (Complex.reCLM.contDiff.sub contDiff_const)).add
      ((Complex.ofRealCLM.contDiff.comp hF).mul contDiff_const)
  have hψd : ∀ z, HasFDerivAt ψ (fderiv ℝ ψ z) z :=
    fun z => (hψ.differentiable (by simp) z).hasFDerivAt
  have hre : ∀ z v, (fderiv ℝ ψ z v).re = v.re := by
    intro z v
    have h1 := (Complex.reCLM.hasFDerivAt.comp z (hψd z))
    have h2 : HasFDerivAt (fun w : ℂ => w.re - z₀.re) Complex.reCLM z :=
      Complex.reCLM.hasFDerivAt.sub_const _
    have hfun : (Complex.reCLM ∘ ψ) = fun w : ℂ => w.re - z₀.re := by
      funext w; simp [ψ]
    rw [hfun] at h1
    have := congrArg (fun L : ℂ →L[ℝ] ℝ => L v) (h1.unique h2)
    simpa using this
  have him : ∀ z v, (fderiv ℝ ψ z v).im = fderiv ℝ F z v := by
    intro z v
    have h1 := (Complex.imCLM.hasFDerivAt.comp z (hψd z))
    have h2 : HasFDerivAt F (fderiv ℝ F z) z := (hF.differentiable (by simp) z).hasFDerivAt
    have hfun : (Complex.imCLM ∘ ψ) = F := by
      funext w; simp [ψ]
    rw [hfun] at h1
    have := congrArg (fun L : ℂ →L[ℝ] ℝ => L v) (h1.unique h2)
    simpa using this
  refine ⟨ψ, hψ, ?_, fun z => ?_⟩
  · have : F z₀ = 0 := by rw [hFeq, ← ht₀, intervalIntegral.integral_same]
    simp [ψ, this]
  · rw [lrc_coord_det, hre, hre, him, hFt]
    simp

end FiniteEnergyPlane

open FiniteEnergyPlane

open scoped ContDiff

theorem solution (f : ℂ → ℝ) (hf : ContDiff ℝ ∞ f) (z₀ : ℂ) :
    ∃ ψ : ℂ → ℂ, ContDiff ℝ ∞ ψ ∧ ψ z₀ = 0 ∧
      ∀ z, LinearMap.det (fderiv ℝ ψ z : ℂ →ₗ[ℝ] ℂ) = f z :=
  exists_contDiff_det_fderiv_eq_aux f hf z₀
