-- Prove2me | solution 1 for Auto.aux_secondGaussian_tail_closed_integral
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T19:18:34.985436+00:00
-- url     : https://prove2.me/submissions/59fd5b16-d8af-425b-8323-00c67ffc887b

module
public import Definitions.hex_e0.hex_2b.Def_LeanNct_Auto_Preliminaries_Gaussians
public import Definitions.hex_c0.hex_5a.Def_LeanNct_Auto_Preliminaries_Notation
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
public import Theorems.hex_56.hex_2f.Thm_Auto_aux_secondGaussian_tail_closed_ae_eq
public import Theorems.hex_70.hex_e3.Thm_Auto_aux_secondGaussian_openTail_integral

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
    (∫ x : ℝ, if (1 / 2 : ℝ) ≤ |x| then |x| ^ (-2 : ℝ) else 0) = 4 := by
  rw [MeasureTheory.integral_congr_ae aux_secondGaussian_tail_closed_ae_eq]
  exact aux_secondGaussian_openTail_integral
end Auto
