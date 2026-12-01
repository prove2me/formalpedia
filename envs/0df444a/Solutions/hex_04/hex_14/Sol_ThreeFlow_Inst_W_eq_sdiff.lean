-- Prove2me | solution 1 for ThreeFlow.Inst.W_eq_sdiff
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T22:32:41.589295+00:00
-- url     : https://prove2.me/submissions/3372328a-cefb-4280-bd37-875baa4d02ec

module
public import Definitions.hex_69.hex_a0.Def_ThreeFlowLib_ThreeFlowLift
public import Definitions.hex_7f.hex_ea.Def_ThreeFlowLib_ThreeFlowForty
public import Theorems.hex_b5.hex_5d.Thm_ThreeFlow_Ends_symm


set_option autoImplicit true
@[expose] public section
public section
open Finset
attribute [local instance low] Classical.propDecidable
open ThreeFlow
open SixFlow
variable {V E : Type*} [Fintype V]
open ThreeFlow.Inst
variable {I : Inst V E}
namespace ThreeFlow.Inst
theorem _root_.solution (I : Inst V E) : I.W = I.S \ {I.z} := (sdiff_singleton_eq_erase _ _).symm
end ThreeFlow.Inst
