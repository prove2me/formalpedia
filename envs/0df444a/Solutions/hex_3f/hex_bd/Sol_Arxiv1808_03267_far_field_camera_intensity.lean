-- Prove2me | solution 1 for Arxiv1808_03267.far_field_camera_intensity
-- status  : ACCEPTED   (prove)
-- author  : @fl-39
-- created : 2026-12-02T14:47:42.809998+00:00
-- url     : https://prove2.me/submissions/a2bcae1d-940d-4fda-a3b3-8be5fda004ec

import Mathlib
import Definitions.hex_f5.hex_ec.Def_Arxiv1808_03267_Basic

open MeasureTheory Filter Topology Arxiv1808_03267
open scoped FourierTransform RealInnerProductSpace

private noncomputable def chirp (lam L : ℝ) (x : Plane) : ℂ :=
  Complex.exp (((Real.pi * ‖x‖ ^ 2 / (lam * L) : ℝ) : ℂ) * Complex.I)

private lemma norm_chirp (lam L : ℝ) (x : Plane) : ‖chirp lam L x‖ = 1 := by
  unfold chirp
  exact Complex.norm_exp_ofReal_mul_I _

private lemma continuous_chirp (lam L : ℝ) : Continuous (chirp lam L) := by
  unfold chirp
  fun_prop

private lemma tendsto_chirp (lam : ℝ) (hlam : 0 < lam) (x : Plane) :
    Tendsto (fun L : ℝ => chirp lam L x) atTop (𝓝 1) := by
  have h0 : Tendsto (fun L : ℝ => Real.pi * ‖x‖ ^ 2 / (lam * L)) atTop (𝓝 0) := by
    have hmul : Tendsto (fun L : ℝ => lam * L) atTop atTop :=
      Tendsto.const_mul_atTop hlam tendsto_id
    exact tendsto_const_nhds.div_atTop hmul
  have hc : Tendsto (fun L : ℝ => ((Real.pi * ‖x‖ ^ 2 / (lam * L) : ℝ) : ℂ) * Complex.I)
      atTop (𝓝 0) := by
    simpa using (Complex.continuous_ofReal.tendsto 0 |>.comp h0).mul_const Complex.I
  simpa [chirp, Function.comp_def, Complex.exp_zero] using
    Complex.continuous_exp.tendsto 0 |>.comp hc

private lemma fresnelField_eq_fourier (lam L : ℝ) (E : Plane → ℂ)
    (x' : Plane) :
    fresnelField lam L E x' =
      Complex.exp (((2 * Real.pi * L / lam : ℝ) : ℂ) * Complex.I) /
          (Complex.I * ((lam * L : ℝ) : ℂ)) *
        Complex.exp (((Real.pi * ‖x'‖ ^ 2 / (lam * L) : ℝ) : ℂ) * Complex.I) *
        𝓕 (fun x => chirp lam L x * E x) ((lam * L)⁻¹ • x') := by
  unfold fresnelField
  rw [mul_assoc (Complex.exp (((2 * Real.pi * L / lam : ℝ) : ℂ) * Complex.I) /
      (Complex.I * ((lam * L : ℝ) : ℂ)))]
  congr 1
  rw [Real.fourier_eq', ← integral_const_mul]
  congr 1
  ext x
  have hnorm : ‖x' - x‖ ^ 2 = ‖x'‖ ^ 2 - 2 * inner ℝ x' x + ‖x‖ ^ 2 := norm_sub_sq_real x' x
  have hinner : inner ℝ x ((lam * L)⁻¹ • x') = (lam * L)⁻¹ * inner ℝ x' x := by
    rw [inner_smul_right, real_inner_comm]
  have hexp_real :
      Real.pi * ‖x' - x‖ ^ 2 / (lam * L) =
        Real.pi * ‖x'‖ ^ 2 / (lam * L) +
          (-2 * Real.pi * inner ℝ x ((lam * L)⁻¹ • x')) +
          Real.pi * ‖x‖ ^ 2 / (lam * L) := by
    rw [hnorm, hinner]
    ring
  have hexp :
      Complex.exp (((Real.pi * ‖x' - x‖ ^ 2 / (lam * L) : ℝ) : ℂ) * Complex.I) =
        Complex.exp (((Real.pi * ‖x'‖ ^ 2 / (lam * L) : ℝ) : ℂ) * Complex.I) *
          Complex.exp (((-2 * Real.pi * inner ℝ x ((lam * L)⁻¹ • x') : ℝ) : ℂ) * Complex.I) *
          chirp lam L x := by
    unfold chirp
    rw [hexp_real]
    push_cast
    rw [add_mul, add_mul, Complex.exp_add, Complex.exp_add]
  rw [hexp]
  simp only [smul_eq_mul]
  ring

theorem solution (lam : ℝ) (hlam : 0 < lam) (Eillum T : Plane → ℂ)
    (hE : Integrable (objectField Eillum T)) (φ : Plane → ℝ) (u : Plane) :
    Tendsto (fun L : ℝ => Complex.I * ((lam * L : ℝ) : ℂ) *
        Complex.exp (-(((2 * Real.pi * L / lam : ℝ) : ℂ) * Complex.I)) *
        Complex.exp (-(((Real.pi * lam * L * ‖u‖ ^ 2 : ℝ) : ℂ) * Complex.I)) *
        fresnelField lam L (objectField Eillum T) ((lam * L) • u))
      atTop (𝓝 (𝓕 (objectField Eillum T) u)) ∧
    (∀ (L : ℝ) (x' : Plane), cameraIntensity lam L φ (objectField Eillum T) x' =
        ‖fresnelField lam L (objectField Eillum T) x'‖ ^ 2) ∧
    Tendsto (fun L : ℝ => (lam * L) ^ 2 *
        cameraIntensity lam L φ (objectField Eillum T) ((lam * L) • u))
      atTop (𝓝 (powerSpectrum (objectField Eillum T) u)) := by
  set E := objectField Eillum T
  have hcam : ∀ (L : ℝ) (x' : Plane),
      cameraIntensity lam L φ E x' = ‖fresnelField lam L E x'‖ ^ 2 := by
    intro L x'
    unfold cameraIntensity phaseMaskField
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  have hlim1 :
      Tendsto (fun L : ℝ => Complex.I * ((lam * L : ℝ) : ℂ) *
          Complex.exp (-(((2 * Real.pi * L / lam : ℝ) : ℂ) * Complex.I)) *
          Complex.exp (-(((Real.pi * lam * L * ‖u‖ ^ 2 : ℝ) : ℂ) * Complex.I)) *
          fresnelField lam L E ((lam * L) • u))
        atTop (𝓝 (𝓕 E u)) := by
    have hF_lim :
        Tendsto (fun L : ℝ => 𝓕 (fun x => chirp lam L x * E x) u) atTop (𝓝 (𝓕 E u)) := by
      simp_rw [Real.fourier_eq']
      refine tendsto_integral_filter_of_dominated_convergence (fun x => ‖E x‖) ?_ ?_ hE.norm ?_
      · refine Eventually.of_forall fun L => ?_
        have h1 : Continuous (fun x : Plane =>
            Complex.exp (((-2 * Real.pi * inner ℝ x u : ℝ) : ℂ) * Complex.I)) := by
          fun_prop
        simp_rw [smul_eq_mul]
        exact h1.aestronglyMeasurable.mul
          ((continuous_chirp lam L).aestronglyMeasurable.mul hE.aestronglyMeasurable)
      · refine Eventually.of_forall fun L => Eventually.of_forall fun x => ?_
        simp only [smul_eq_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, norm_chirp, one_mul,
          le_refl]
      · refine Eventually.of_forall fun x => ?_
        have hch := tendsto_chirp lam hlam x
        simpa [smul_eq_mul] using
          ((hch.mul_const (E x)).const_mul
            (Complex.exp (((-2 * Real.pi * inner ℝ x u : ℝ) : ℂ) * Complex.I)))
    refine hF_lim.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with L hL
    have hlamL_pos : 0 < lam * L := mul_pos hlam hL
    have hlamL_ne : lam * L ≠ 0 := ne_of_gt hlamL_pos
    rw [fresnelField_eq_fourier lam L E ((lam * L) • u)]
    have hsmul : (lam * L)⁻¹ • ((lam * L) • u) = u := inv_smul_smul₀ hlamL_ne u
    rw [hsmul]
    have hnorm_u : Real.pi * ‖(lam * L) • u‖ ^ 2 / (lam * L) = Real.pi * lam * L * ‖u‖ ^ 2 := by
      rw [norm_smul, Real.norm_of_nonneg (le_of_lt hlamL_pos)]
      field_simp [hlamL_ne]
    rw [hnorm_u]
    have hden : Complex.I * ((lam * L : ℝ) : ℂ) ≠ 0 :=
      mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hlamL_ne)
    have hexp1 :
        Complex.exp (-(((2 * Real.pi * L / lam : ℝ) : ℂ) * Complex.I)) *
          Complex.exp (((2 * Real.pi * L / lam : ℝ) : ℂ) * Complex.I) = 1 := by
      rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero]
    have hexp2 :
        Complex.exp (-(((Real.pi * lam * L * ‖u‖ ^ 2 : ℝ) : ℂ) * Complex.I)) *
          Complex.exp (((Real.pi * lam * L * ‖u‖ ^ 2 : ℝ) : ℂ) * Complex.I) = 1 := by
      rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero]
    calc
      𝓕 (fun x => chirp lam L x * E x) u
          = (Complex.I * ((lam * L : ℝ) : ℂ) / (Complex.I * ((lam * L : ℝ) : ℂ))) *
            (Complex.exp (-(((2 * Real.pi * L / lam : ℝ) : ℂ) * Complex.I)) *
              Complex.exp (((2 * Real.pi * L / lam : ℝ) : ℂ) * Complex.I)) *
            (Complex.exp (-(((Real.pi * lam * L * ‖u‖ ^ 2 : ℝ) : ℂ) * Complex.I)) *
              Complex.exp (((Real.pi * lam * L * ‖u‖ ^ 2 : ℝ) : ℂ) * Complex.I)) *
            𝓕 (fun x => chirp lam L x * E x) u := by
              rw [div_self hden, hexp1, hexp2]; ring
      _ = Complex.I * ((lam * L : ℝ) : ℂ) *
            Complex.exp (-(((2 * Real.pi * L / lam : ℝ) : ℂ) * Complex.I)) *
            Complex.exp (-(((Real.pi * lam * L * ‖u‖ ^ 2 : ℝ) : ℂ) * Complex.I)) *
            (Complex.exp (((2 * Real.pi * L / lam : ℝ) : ℂ) * Complex.I) /
                (Complex.I * ((lam * L : ℝ) : ℂ)) *
              Complex.exp (((Real.pi * lam * L * ‖u‖ ^ 2 : ℝ) : ℂ) * Complex.I) *
              𝓕 (fun x => chirp lam L x * E x) u) := by
              ring
  refine ⟨hlim1, hcam, ?_⟩
  have hnorm_lim :
      Tendsto (fun L : ℝ =>
        ‖Complex.I * ((lam * L : ℝ) : ℂ) *
          Complex.exp (-(((2 * Real.pi * L / lam : ℝ) : ℂ) * Complex.I)) *
          Complex.exp (-(((Real.pi * lam * L * ‖u‖ ^ 2 : ℝ) : ℂ) * Complex.I)) *
          fresnelField lam L E ((lam * L) • u)‖ ^ 2)
        atTop (𝓝 (powerSpectrum E u)) := by
    unfold powerSpectrum
    exact ((continuous_norm.pow 2).tendsto (𝓕 E u)).comp hlim1
  refine hnorm_lim.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with L hL
  have hlamL_pos : 0 < lam * L := mul_pos hlam hL
  rw [hcam]
  have he1 : ‖Complex.exp (-(((2 * Real.pi * L / lam : ℝ) : ℂ) * Complex.I))‖ = 1 := by
    have : -(((2 * Real.pi * L / lam : ℝ) : ℂ) * Complex.I) =
        ((-(2 * Real.pi * L / lam) : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [this, Complex.norm_exp_ofReal_mul_I]
  have he2 : ‖Complex.exp (-(((Real.pi * lam * L * ‖u‖ ^ 2 : ℝ) : ℂ) * Complex.I))‖ = 1 := by
    have : -(((Real.pi * lam * L * ‖u‖ ^ 2 : ℝ) : ℂ) * Complex.I) =
        ((-(Real.pi * lam * L * ‖u‖ ^ 2) : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [this, Complex.norm_exp_ofReal_mul_I]
  simp only [norm_mul, Complex.norm_I, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hlamL_pos),
    he1, he2, one_mul, mul_one, mul_pow]
