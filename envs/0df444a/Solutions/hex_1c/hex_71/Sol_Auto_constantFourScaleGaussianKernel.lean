-- Prove2me | solution 1 for Auto.constantFourScaleGaussianKernel
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:38:29.377783+00:00
-- url     : https://prove2.me/submissions/06ad35b2-0393-49a5-abd2-65e27ad3f060

module
public import Definitions.hex_e0.hex_2b.Def_LeanNct_Auto_Preliminaries_Gaussians
public import Definitions.hex_c0.hex_5a.Def_LeanNct_Auto_Preliminaries_Notation
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
public import Theorems.hex_f5.hex_98.Thm_Auto_aux_C_fourScaleGaussianKernel_bound
public import Theorems.hex_a5.hex_7c.Thm_Auto_aux_C_fourScaleGaussianKernel_two_lt_value
public import Theorems.hex_13.hex_ef.Thm_Auto_aux_C_fourScaleGaussianKernel_three_lt_value

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter
open scoped BigOperators FourierTransform Real RealInnerProductSpace Convolution Pointwise
open scoped EuclideanSpace
noncomputable section
namespace Auto
theorem _root_.solution :
    (∀ N : ℕ, C_fourScaleGaussianKernel N ≤ (2 : ℝ) ^ (25 * (N + 1) ^ 3)) ∧
      C_fourScaleGaussianKernel 2 < (2 : ℝ) ^ 40 ∧
        C_fourScaleGaussianKernel 3 < (2 : ℝ) ^ 63 := by
  exact ⟨aux_C_fourScaleGaussianKernel_bound,
    aux_C_fourScaleGaussianKernel_two_lt_value.trans (by norm_num),
    aux_C_fourScaleGaussianKernel_three_lt_value.trans (by norm_num)⟩
end Auto
