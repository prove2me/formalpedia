-- Prove2me | solution 1 for Auto.aux_diagonalSquareRoot_inverseFourier_real_of_even
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T21:11:27.926435+00:00
-- url     : https://prove2.me/submissions/713df7e6-cb66-4814-bf8a-f705c3947fb7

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
theorem _root_.solution (f : ℝ → ℝ) (hf : Integrable f)
    (heven : ∀ ξ : ℝ, f (-ξ) = f ξ) (x : ℝ) :
    (FourierTransformInv.fourierInv (fun ξ : ℝ => (f ξ : ℂ)) x).im = 0 := by
  rw [Real.fourierInv_eq']
  have hInt : Integrable (fun ξ : ℝ =>
      Complex.exp ((↑(2 * Real.pi * ⟪ξ, x⟫) : ℂ) * Complex.I) • (f ξ : ℂ)) := by
    have h := (Real.fourierIntegral_convergent_iff
      (f := fun ξ : ℝ => (f ξ : ℂ)) (μ := volume) (-x)).mpr hf.ofReal
    simpa [Circle.smul_def, Real.fourierChar_apply, Real.inner_apply] using h
  change Complex.imCLM (∫ ξ : ℝ,
    Complex.exp ((↑(2 * Real.pi * ⟪ξ, x⟫) : ℂ) * Complex.I) • (f ξ : ℂ)) = 0
  rw [← Complex.imCLM.integral_comp_comm hInt]
  let q : ℝ → ℝ := fun ξ =>
    (Complex.exp ((↑(2 * Real.pi * ⟪ξ, x⟫) : ℂ) * Complex.I) • (f ξ : ℂ)).im
  change (∫ ξ : ℝ, q ξ) = 0
  have hodd (ξ : ℝ) : q (-ξ) = -q ξ := by
    dsimp [q]
    simp only [starRingEnd_apply, star_trivial]
    rw [heven]
    have hphase : 2 * Real.pi * (x * -ξ) = -(2 * Real.pi * (x * ξ)) := by ring
    rw [hphase, Complex.ofReal_neg, neg_mul]
    rw [Complex.mul_im, Complex.mul_im]
    simp [Complex.exp_re, Complex.exp_im, Real.sin_neg]
  have hchange : (∫ ξ : ℝ, q (-ξ)) = ∫ ξ : ℝ, q ξ :=
    integral_neg_eq_self q volume
  have hanti : (∫ ξ : ℝ, q ξ) = -(∫ ξ : ℝ, q ξ) := by
    calc
      ∫ ξ : ℝ, q ξ = ∫ ξ : ℝ, q (-ξ) := hchange.symm
      _ = ∫ ξ : ℝ, -q ξ := by
        apply integral_congr_ae
        filter_upwards [] with ξ
        exact hodd ξ
      _ = -(∫ ξ : ℝ, q ξ) := by simpa using (integral_neg q)
  linarith
end Auto
