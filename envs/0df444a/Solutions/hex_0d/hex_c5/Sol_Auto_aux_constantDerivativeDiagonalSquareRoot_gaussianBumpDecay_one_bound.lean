-- Prove2me | solution 1 for Auto.aux_constantDerivativeDiagonalSquareRoot_gaussianBumpDecay_one_bound
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T19:02:09.056187+00:00
-- url     : https://prove2.me/submissions/69a7843a-cf95-4e3e-8659-a369d46a3be0

module
public import Definitions.hex_e0.hex_2b.Def_LeanNct_Auto_Preliminaries_Gaussians
public import Definitions.hex_c0.hex_5a.Def_LeanNct_Auto_Preliminaries_Notation
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
public import Theorems.hex_f6.hex_28.Thm_Auto_aux_constantDiagonalSquareRoot_gaussianBumpDecay_zero_bound

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter
open scoped BigOperators FourierTransform Real RealInnerProductSpace Convolution Pointwise
open scoped EuclideanSpace
noncomputable section
namespace Auto
theorem _root_.solution (N : ℕ) :
    C_gaussianBumpDecay 1 N ≤ (2 : ℝ) ^ ((N + 1) ^ 2 + 4) := by
  rw [C_gaussianBumpDecay]
  norm_num [Real.rpow_one, Real.sqrt_eq_rpow]
  have hzero : (4 * ((N : ℝ) + 1)) ^ ((N : ℝ) / 2) ≤
      (2 : ℝ) ^ ((N + 1) ^ 2) := by
    simpa [C_gaussianBumpDecay, Real.rpow_zero, Real.rpow_one] using
      aux_constantDiagonalSquareRoot_gaussianBumpDecay_zero_bound N
  have hroot : (76 : ℝ) ^ (1 / 2 : ℝ) ≤ 16 := by
    rw [← Real.sqrt_eq_rpow]
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 76),
      Real.sqrt_nonneg (76 : ℝ)]
  calc
    76 ^ (1 / 2 : ℝ) * (4 * ((N : ℝ) + 1)) ^ ((N : ℝ) / 2) ≤
        16 * (2 : ℝ) ^ ((N + 1) ^ 2) := by
      apply mul_le_mul hroot hzero
      · positivity
      · norm_num
    _ = (2 : ℝ) ^ ((N + 1) ^ 2 + 4) := by
      rw [pow_add]
      norm_num
      ring
end Auto
