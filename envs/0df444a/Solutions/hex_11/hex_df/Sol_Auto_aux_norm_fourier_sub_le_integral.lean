-- Prove2me | solution 1 for Auto.aux_norm_fourier_sub_le_integral
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T18:17:46.413439+00:00
-- url     : https://prove2.me/submissions/884886dd-53c2-414a-b989-b54c252ab9fb

module
public import Definitions.hex_e0.hex_2b.Def_LeanNct_Auto_Preliminaries_Gaussians
public import Definitions.hex_c0.hex_5a.Def_LeanNct_Auto_Preliminaries_Notation
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter
open scoped BigOperators FourierTransform Real RealInnerProductSpace Convolution Pointwise
open scoped EuclideanSpace
noncomputable section
namespace Auto
theorem _root_.solution (f g : ℝ → ℝ)
    (hf : Integrable f) (hg : Integrable g) (xi : ℝ) :
    ‖𝓕 (fun x : ℝ => (f x : ℂ)) xi - 𝓕 (fun x : ℝ => (g x : ℂ)) xi‖ ≤
      ∫ x : ℝ, |f x - g x| := by
  have hphaseF : Integrable (fun v : ℝ => 𝐞 (-(v * xi)) • (f v : ℂ)) := by
    simpa only [Real.inner_apply] using
      (Real.fourierIntegral_convergent_iff xi).2 hf.ofReal
  have hphaseG : Integrable (fun v : ℝ => 𝐞 (-(v * xi)) • (g v : ℂ)) := by
    simpa only [Real.inner_apply] using
      (Real.fourierIntegral_convergent_iff xi).2 hg.ofReal
  rw [Real.fourier_real_eq, Real.fourier_real_eq, ← integral_sub hphaseF hphaseG]
  calc
    ‖∫ v : ℝ, 𝐞 (-(v * xi)) • (f v : ℂ) - 𝐞 (-(v * xi)) • (g v : ℂ)‖ =
        ‖∫ v : ℝ, 𝐞 (-(v * xi)) • ((f v - g v : ℝ) : ℂ)‖ := by
      congr 2
      funext v
      simp only [smul_sub, Complex.ofReal_sub]
    _ ≤ ∫ v : ℝ, ‖𝐞 (-(v * xi)) • ((f v - g v : ℝ) : ℂ)‖ :=
      norm_integral_le_integral_norm _
    _ = ∫ v : ℝ, |f v - g v| := by
      apply integral_congr_ae
      filter_upwards [] with v
      simp only [Circle.norm_smul, Complex.norm_real, Real.norm_eq_abs]
end Auto
