-- Prove2me | solution 1 for Auto.constantGaussianBumpEstimate
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T19:05:56.106038+00:00
-- url     : https://prove2.me/submissions/cb2f725d-c11d-428c-bb86-8ccfca51eeb3

module
public import Definitions.hex_e0.hex_2b.Def_LeanNct_Auto_Preliminaries_Gaussians
public import Definitions.hex_c0.hex_5a.Def_LeanNct_Auto_Preliminaries_Notation
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
public import Theorems.hex_4c.hex_59.Thm_Auto_aux_C_gaussianBumpEstimate_bound
public import Theorems.hex_6f.hex_3b.Thm_Auto_aux_C_gaussianBumpEstimate_zero_lt_81
public import Theorems.hex_fc.hex_51.Thm_Auto_aux_C_gaussianBumpEstimate_one_lt_95
public import Theorems.hex_e2.hex_83.Thm_Auto_aux_C_gaussianBumpEstimate_two_lt_124
public import Theorems.hex_a8.hex_68.Thm_Auto_aux_C_gaussianBumpEstimate_three_lt_176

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
    C_gaussianBumpEstimate N ≤ (2 : ℝ) ^ (8 * (N + 1) ^ 2) ∧
      C_gaussianBumpEstimate 0 < 81 ∧ C_gaussianBumpEstimate 1 < 95 ∧
        C_gaussianBumpEstimate 2 < 124 ∧ C_gaussianBumpEstimate 3 < 176 := by
  exact ⟨aux_C_gaussianBumpEstimate_bound N,
    aux_C_gaussianBumpEstimate_zero_lt_81,
    aux_C_gaussianBumpEstimate_one_lt_95,
    aux_C_gaussianBumpEstimate_two_lt_124,
    aux_C_gaussianBumpEstimate_three_lt_176⟩
end Auto
