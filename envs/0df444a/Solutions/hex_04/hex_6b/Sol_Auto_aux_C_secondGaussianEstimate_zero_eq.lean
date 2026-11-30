-- Prove2me | solution 1 for Auto.aux_C_secondGaussianEstimate_zero_eq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T09:33:37.911028+00:00
-- url     : https://prove2.me/submissions/02f9c49d-1166-4cb5-9fa7-7009a1eb9a31

module
public import Definitions.hex_e0.hex_2b.Def_LeanNct_Auto_Preliminaries_Gaussians
public import Definitions.hex_c0.hex_5a.Def_LeanNct_Auto_Preliminaries_Notation
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
public import Theorems.hex_f4.hex_1e.Thm_Auto_aux_C_secondGaussianEstimate_eq_q_sum

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter
open scoped BigOperators FourierTransform Real RealInnerProductSpace Convolution Pointwise
open scoped EuclideanSpace
noncomputable section
namespace Auto
theorem _root_.solution : C_secondGaussianEstimate 0 =
    8 * C_gaussianBumpEstimate 0 * C_faaDiBruno 0 := by
  rw [aux_C_secondGaussianEstimate_eq_q_sum]
  norm_num [Finset.sum_range_succ]
  ring
end Auto
