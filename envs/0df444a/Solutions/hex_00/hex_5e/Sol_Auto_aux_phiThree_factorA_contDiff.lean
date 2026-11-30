-- Prove2me | solution 1 for Auto.aux_phiThree.factorA_contDiff
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T10:06:27.658495+00:00
-- url     : https://prove2.me/submissions/3ea3468d-d5fb-403b-aac3-7bf53c4fbcc5

module
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Mathlib.MeasureTheory.Function.LpSpace.DomAct.Continuous
public import Definitions.hex_d9.hex_6b.Def_LeanNct_Auto_Reduction_SmoothingDecomposition
public import Theorems.hex_62.hex_62.Thm_Auto_aux_phiThree_icoC_fourier_contDiff

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter Set
open scoped BigOperators FourierTransform Real ENNReal DomAddAct Convolution
noncomputable section
open Auto.aux_phiThree
namespace Auto.aux_phiThree
theorem _root_.solution (k : ℤ) (q : ℕ) :
    ContDiff ℝ q (factorA k) := by
  unfold factorA
  apply contDiff_const.mul
  apply ((icoC_fourier_contDiff q).comp (by fun_prop)).sub contDiff_const
end Auto.aux_phiThree
