-- Prove2me | solution 1 for Auto.aux_inv_two_pi_lt_sixth
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T15:55:32.016179+00:00
-- url     : https://prove2.me/submissions/4c31b7a5-5e58-4afa-b553-3204c4dfa45d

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
theorem _root_.solution : (2 * Real.pi)⁻¹ < (1 / 6 : ℝ) := by
  calc
    (2 * Real.pi)⁻¹ < (6 : ℝ)⁻¹ :=
      (inv_lt_inv₀ (by positivity) (by norm_num)).mpr
        (by nlinarith [Real.pi_gt_three])
    _ = 1 / 6 := by norm_num
end Auto
