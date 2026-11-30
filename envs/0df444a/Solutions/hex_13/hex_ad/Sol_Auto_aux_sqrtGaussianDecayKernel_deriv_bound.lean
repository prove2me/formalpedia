-- Prove2me | solution 1 for Auto.aux_sqrtGaussianDecayKernel_deriv_bound
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T18:59:30.841136+00:00
-- url     : https://prove2.me/submissions/6ecb2d4d-4099-4e75-9350-0d2c47dbb31c

module
public import Definitions.hex_e0.hex_2b.Def_LeanNct_Auto_Preliminaries_Gaussians
public import Definitions.hex_c0.hex_5a.Def_LeanNct_Auto_Preliminaries_Notation
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
public import Theorems.hex_a8.hex_6a.Thm_Auto_aux_derivativeDiagonalSquareRoot_coefficient_tsum_le_one
public import Theorems.hex_9d.hex_a7.Thm_Auto_aux_derivativeDiagonalSquareRoot_C_gaussianBumpDecay_nonneg
public import Theorems.hex_b2.hex_9f.Thm_Auto_aux_derivativeDiagonalSquareRoot_derivTerms_summable
public import Theorems.hex_79.hex_73.Thm_Auto_aux_derivativeDiagonalSquareRoot_derivTerm_le_bracket
public import Theorems.hex_4b.hex_78.Thm_Auto_aux_derivativeDiagonalSquareRoot_derivTerms_majorant_summable
public import Theorems.hex_17.hex_3b.Thm_Auto_aux_derivativeDiagonalSquareRoot_kernel_deriv_eq_tsum

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter
open scoped BigOperators FourierTransform Real RealInnerProductSpace Convolution Pointwise
open scoped EuclideanSpace
noncomputable section
namespace Auto
theorem _root_.solution (x : ℝ) :
    |deriv aux_sqrtGaussianDecayKernel x| ≤
      C_gaussianBumpDecay 1 2 * bracketBump x ^ 2 := by
  have hsumAbs :
      |∑' n : ℕ, aux_sqrtGaussianCoefficient n *
          deriv (gaussianRescale (Real.sqrt ((n + 1 : ℕ) : ℝ))) x| ≤
        ∑' n : ℕ, |aux_sqrtGaussianCoefficient n *
          deriv (gaussianRescale (Real.sqrt ((n + 1 : ℕ) : ℝ))) x| :=
    norm_tsum_le_tsum_norm
      (aux_derivativeDiagonalSquareRoot_derivTerms_summable x).norm
  have hmajorant :
      ∑' n : ℕ, |aux_sqrtGaussianCoefficient n *
          deriv (gaussianRescale (Real.sqrt ((n + 1 : ℕ) : ℝ))) x| ≤
        ∑' n : ℕ, C_gaussianBumpDecay 1 2 * bracketBump x ^ 2 *
          aux_sqrtGaussianCoefficient n :=
    Summable.tsum_le_tsum
      (aux_derivativeDiagonalSquareRoot_derivTerm_le_bracket x)
      (aux_derivativeDiagonalSquareRoot_derivTerms_summable x).norm
      (aux_derivativeDiagonalSquareRoot_derivTerms_majorant_summable x)
  have hlast :
      ∑' n : ℕ, C_gaussianBumpDecay 1 2 * bracketBump x ^ 2 *
          aux_sqrtGaussianCoefficient n ≤ C_gaussianBumpDecay 1 2 * bracketBump x ^ 2 := by
    calc
      ∑' n : ℕ, C_gaussianBumpDecay 1 2 * bracketBump x ^ 2 *
          aux_sqrtGaussianCoefficient n = C_gaussianBumpDecay 1 2 * bracketBump x ^ 2 *
          ∑' n : ℕ, aux_sqrtGaussianCoefficient n := by
        rw [tsum_mul_left]
      _ ≤ C_gaussianBumpDecay 1 2 * bracketBump x ^ 2 * 1 :=
        mul_le_mul_of_nonneg_left
          aux_derivativeDiagonalSquareRoot_coefficient_tsum_le_one
          (mul_nonneg (aux_derivativeDiagonalSquareRoot_C_gaussianBumpDecay_nonneg 1 2)
            (sq_nonneg (bracketBump x)))
      _ = C_gaussianBumpDecay 1 2 * bracketBump x ^ 2 := by ring
  calc
    |deriv aux_sqrtGaussianDecayKernel x| =
        |∑' n : ℕ, aux_sqrtGaussianCoefficient n *
          deriv (gaussianRescale (Real.sqrt ((n + 1 : ℕ) : ℝ))) x| := by
      rw [aux_derivativeDiagonalSquareRoot_kernel_deriv_eq_tsum]
    _ ≤ ∑' n : ℕ, |aux_sqrtGaussianCoefficient n *
        deriv (gaussianRescale (Real.sqrt ((n + 1 : ℕ) : ℝ))) x| := hsumAbs
    _ ≤ ∑' n : ℕ, C_gaussianBumpDecay 1 2 * bracketBump x ^ 2 *
        aux_sqrtGaussianCoefficient n := hmajorant
    _ ≤ C_gaussianBumpDecay 1 2 * bracketBump x ^ 2 := hlast
end Auto
