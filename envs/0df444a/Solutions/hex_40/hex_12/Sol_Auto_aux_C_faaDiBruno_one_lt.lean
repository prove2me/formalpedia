-- Prove2me | solution 1 for Auto.aux_C_faaDiBruno_one_lt
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T19:09:47.762141+00:00
-- url     : https://prove2.me/submissions/974dc8d7-8b96-4bda-b16b-e486a040a815

module
public import Definitions.hex_e0.hex_2b.Def_LeanNct_Auto_Preliminaries_Gaussians
public import Definitions.hex_c0.hex_5a.Def_LeanNct_Auto_Preliminaries_Notation
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
public import Theorems.hex_6f.hex_5e.Thm_Auto_aux_C_gaussianBumpDecay_nonneg
public import Theorems.hex_3f.hex_6c.Thm_Auto_aux_C_derivativeEstimateForG_le
public import Theorems.hex_f2.hex_b7.Thm_Auto_aux_C_gaussianBumpDecay_one_three_le
public import Theorems.hex_54.hex_67.Thm_Auto_aux_C_faaDiBruno_one_eq

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter
open scoped BigOperators FourierTransform Real RealInnerProductSpace Convolution Pointwise
open scoped EuclideanSpace
noncomputable section
namespace Auto
theorem _root_.solution : C_faaDiBruno 1 < 27648 := by
  rw [aux_C_faaDiBruno_one_eq]
  have hderiv : C_derivativeEstimateForG 1 ≤ 9 := by
    calc
      C_derivativeEstimateForG 1 ≤ ((1 : ℕ).factorial : ℝ) * (3 : ℝ) ^ (1 + 1) :=
        aux_C_derivativeEstimateForG_le 1
      _ = 9 := by norm_num
  calc
    4 * C_derivativeEstimateForG 1 * C_gaussianBumpDecay 1 3 ≤ 4 * 9 * 576 := by
      apply mul_le_mul
      · exact mul_le_mul_of_nonneg_left hderiv (by norm_num)
      · exact aux_C_gaussianBumpDecay_one_three_le
      · exact aux_C_gaussianBumpDecay_nonneg 1 3
      · positivity
    _ < 27648 := by norm_num
end Auto
