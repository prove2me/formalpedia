-- Prove2me | solution 1 for Auto.aux_gaussianEstimate_coeff_odd_zero
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T18:23:35.409524+00:00
-- url     : https://prove2.me/submissions/8606f1fd-980d-452d-97d2-7d3b2e3e8a65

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
theorem _root_.solution (q : ℕ) :
    aux_gaussianEstimate_coeff (2 * q + 1) 0 =
      2 * Real.pi * aux_gaussianEstimate_coeff (2 * q) 0 := by
  simp only [aux_gaussianEstimate_coeff, Nat.factorial_zero, Nat.cast_one, mul_zero, tsub_zero,
    one_mul]
  have h1 : ((2 * q + 1).factorial : ℝ) ≠ 0 := by positivity
  have h2 : ((2 * q).factorial : ℝ) ≠ 0 := by positivity
  rw [div_self h1, div_self h2]
  rw [show 2 * q + 1 = 2 * q + 1 by omega, pow_succ, pow_succ]
  ring
end Auto
