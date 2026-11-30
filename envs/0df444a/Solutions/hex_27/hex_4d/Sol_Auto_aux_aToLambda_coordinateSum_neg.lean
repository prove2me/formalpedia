-- Prove2me | solution 1 for Auto.aux_aToLambda.coordinateSum_neg
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T09:07:58.286444+00:00
-- url     : https://prove2.me/submissions/4860d6cf-3c3d-4790-8e25-163782163fcd

module
public import Definitions.hex_32.hex_77.Def_LeanNct_Auto_Reduction_TwistedAverages
public import Definitions.hex_f7.hex_10.Def_LeanNct_Auto_Preliminaries_MKernels
public import Definitions.hex_3f.hex_bb.Def_LeanNct_Auto_Reduction_AToLambda

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open scoped BigOperators ENNReal
noncomputable section
open Auto.aux_aToLambda
variable {n : ℕ}
namespace Auto.aux_aToLambda
theorem _root_.solution (d : ℕ) (x : RealVector d) :
    coordinateSum (-x) = -coordinateSum x := by
  simp [coordinateSum, Finset.sum_neg_distrib]
end Auto.aux_aToLambda
