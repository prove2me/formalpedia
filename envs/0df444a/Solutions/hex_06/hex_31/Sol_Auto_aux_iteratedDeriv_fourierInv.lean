-- Prove2me | solution 1 for Auto.aux_iteratedDeriv_fourierInv
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T18:18:24.142875+00:00
-- url     : https://prove2.me/submissions/203bd606-7ed1-4a69-b972-379db2503665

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
theorem _root_.solution (m : ℕ) (hat : ℝ → ℂ)
    (hmom : ∀ n : ℕ, n ≤ m → Integrable (fun xi : ℝ => xi ^ n • hat xi)) (x : ℝ) :
    iteratedDeriv m (FourierTransformInv.fourierInv hat) x =
      FourierTransformInv.fourierInv
        (fun xi : ℝ => (2 * Real.pi * Complex.I * (xi : ℂ)) ^ m * hat xi) x := by
  rw [show (FourierTransformInv.fourierInv hat) =
      fun t => FourierTransform.fourier hat (-t) by
    funext t
    exact Real.fourierInv_eq_fourier_neg hat t]
  rw [iteratedDeriv_comp_neg]
  rw [Real.iteratedDeriv_fourier (N := (m : ℕ∞))
    (fun n hn => hmom n (by exact_mod_cast hn)) (by simp)]
  rw [Real.fourierInv_eq_fourier_neg]
  rw [Complex.real_smul]
  push_cast
  rw [← smul_eq_mul]
  rw [Real.fourier_eq, Real.fourier_eq]
  rw [← integral_smul]
  apply integral_congr_ae
  filter_upwards [] with xi
  simp only [smul_eq_mul]
  have hsign : ((-2 : ℂ) ^ m) * (-1) ^ m = 2 ^ m := by
    rw [← mul_pow]
    norm_num
  ring_nf
  simp only [Circle.smul_def, smul_eq_mul]
  calc
    ↑(𝐞 (-⟪xi, -x⟫)) * (↑Real.pi ^ m * Complex.I ^ m * ↑xi ^ m * hat xi * (-2) ^ m) *
        (-1) ^ m =
      ↑(𝐞 (-⟪xi, -x⟫)) * (↑Real.pi ^ m * Complex.I ^ m * ↑xi ^ m * hat xi *
        (((-2 : ℂ) ^ m) * (-1) ^ m)) := by ring
    _ = ↑(𝐞 (-⟪xi, -x⟫)) * (↑Real.pi ^ m * Complex.I ^ m * ↑xi ^ m * hat xi * 2 ^ m) := by
      rw [hsign]
end Auto
