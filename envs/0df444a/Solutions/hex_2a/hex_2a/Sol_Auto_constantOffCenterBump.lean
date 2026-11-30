-- Prove2me | solution 1 for Auto.constantOffCenterBump
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:02:21.648519+00:00
-- url     : https://prove2.me/submissions/fefa80c1-b551-42a6-8aea-d60f615a6afd

module
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set
open scoped BigOperators FourierTransform Real RealInnerProductSpace
noncomputable section
namespace Auto
theorem _root_.solution : C_thetaTOffcenter ≤ 133 := by
  norm_num [C_thetaTOffcenter]
end Auto
