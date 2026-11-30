-- Prove2me | solution 1 for Auto.aux_fourier_standardBumpComplexIntervalIndicator_sinc
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T18:19:00.586075+00:00
-- url     : https://prove2.me/submissions/7a6e37de-4519-49de-8501-cdfc5bbff689

module
public import Definitions.hex_e0.hex_2b.Def_LeanNct_Auto_Preliminaries_Gaussians
public import Definitions.hex_c0.hex_5a.Def_LeanNct_Auto_Preliminaries_Notation
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
public import Theorems.hex_c9.hex_8a.Thm_Auto_aux_fourier_standardBumpComplexIntervalIndicator_to_interval

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter
open scoped BigOperators FourierTransform Real RealInnerProductSpace Convolution Pointwise
open scoped EuclideanSpace
noncomputable section
namespace Auto
theorem _root_.solution (r x : ℝ) (hr : 0 ≤ r) :
    𝓕 (aux_standardBumpComplexIntervalIndicator r) x =
      (2 * r * Real.sinc (2 * Real.pi * r * x) : ℂ) := by
  rw [aux_fourier_standardBumpComplexIntervalIndicator_to_interval r x hr]
  by_cases hx : x = 0
  · subst x
    simp
    ring
  let c : ℝ := -2 * Real.pi * x
  have hc : c ≠ 0 := by
    dsimp [c]
    positivity
  have hphase (v : ℝ) : -2 * Real.pi * v * x = c * v := by
    dsimp [c]
    ring
  simp_rw [hphase]
  rw [intervalIntegral.integral_comp_mul_left (fun t : ℝ =>
    Complex.exp ((t : ℂ) * Complex.I)) hc]
  have hbounds : c * -r = -(c * r) := by ring
  rw [hbounds, integral_exp_mul_I_eq_sinc]
  simp only [Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_mul]
  have hcr : c * r = -(2 * Real.pi * r * x) := by
    dsimp [c]
    ring
  rw [hcr, Real.sinc_neg]
  have hcc : (c : ℂ) ≠ 0 := by exact_mod_cast hc
  field_simp
end Auto
