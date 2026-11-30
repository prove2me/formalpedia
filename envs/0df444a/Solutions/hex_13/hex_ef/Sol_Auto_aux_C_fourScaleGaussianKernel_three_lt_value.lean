-- Prove2me | solution 1 for Auto.aux_C_fourScaleGaussianKernel_three_lt_value
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T19:49:02.011751+00:00
-- url     : https://prove2.me/submissions/4e4a08ee-8c99-4a5c-a727-85f69f1a8000

module
public import Definitions.hex_e0.hex_2b.Def_LeanNct_Auto_Preliminaries_Gaussians
public import Definitions.hex_c0.hex_5a.Def_LeanNct_Auto_Preliminaries_Notation
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
public import Theorems.hex_16.hex_65.Thm_Auto_constantGaussianBumpEstimate
public import Theorems.hex_52.hex_82.Thm_Auto_aux_C_secondGaussianEstimate_three_lt_value
public import Theorems.hex_6f.hex_08.Thm_Auto_constantSecondGaussianEstimate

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
    C_fourScaleGaussianKernel 3 < 6136564156458101504 := by
  have hG0 : C_gaussianBumpEstimate 0 < 81 :=
    (constantGaussianBumpEstimate 0).2.1
  have hG3 : C_gaussianBumpEstimate 3 < 176 :=
    (constantGaussianBumpEstimate 3).2.2.2.2
  have hS0 : C_secondGaussianEstimate 0 < (2 : ℝ) ^ 16 :=
    (constantSecondGaussianEstimate 0).2.1
  have hS3 : C_secondGaussianEstimate 3 < 767070519557262336 :=
    aux_C_secondGaussianEstimate_three_lt_value
  have hGmax : max (C_gaussianBumpEstimate 0) (C_gaussianBumpEstimate 3) < 176 := by
    apply max_lt
    · exact hG0.trans (by norm_num)
    · exact hG3
  have hSmax : max (C_secondGaussianEstimate 0) (C_secondGaussianEstimate 3) <
      767070519557262336 := by
    apply max_lt
    · exact hS0.trans (by norm_num)
    · exact hS3
  rw [C_fourScaleGaussianKernel, C_smoothDecay2]
  calc
    2 * (2 : ℝ) ^ 3 * max (C_gaussianBumpEstimate 0) (C_gaussianBumpEstimate 3) +
        (2 : ℝ) ^ 3 * max (C_secondGaussianEstimate 0) (C_secondGaussianEstimate 3) <
        2 * (2 : ℝ) ^ 3 * 176 + (2 : ℝ) ^ 3 * 767070519557262336 :=
      add_lt_add
        (mul_lt_mul_of_pos_left hGmax (by positivity))
        (mul_lt_mul_of_pos_left hSmax (by positivity))
    _ = 6136564156458101504 := by norm_num
end Auto
