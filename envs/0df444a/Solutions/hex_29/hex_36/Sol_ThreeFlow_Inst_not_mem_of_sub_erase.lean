-- Prove2me | solution 1 for ThreeFlow.Inst.not_mem_of_sub_erase
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T22:42:52.985492+00:00
-- url     : https://prove2.me/submissions/06cb3cae-e606-4253-bbde-18d8f8b0cfca

module
public import Definitions.hex_54.hex_1a.Def_ThreeFlowLib_ThreeFlowSix
public import Definitions.hex_bc.hex_6e.Def_ThreeFlowLib_ThreeFlowFive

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
theorem _root_.solution {x : V} {Y : Finset V} (h : Y ⊆ I.W.erase x) : x ∉ Y :=
  fun hx => notMem_erase x _ (h hx)
end ThreeFlow.Inst
