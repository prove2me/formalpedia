-- Prove2me | solution 1 for ThreeFlow.Inst.z_not_mem_of
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T22:11:54.155325+00:00
-- url     : https://prove2.me/submissions/4af9658f-3fcd-443c-ae99-bb78417341cc

module
public import Definitions.hex_f9.hex_c9.Def_ThreeFlowLib_ThreeFlowDelete
public import Definitions.hex_92.hex_e2.Def_ThreeFlowLib_ThreeFlowContract
public import Theorems.hex_a8.hex_e9.Thm_ThreeFlow_Inst_mem_W


set_option autoImplicit true
@[expose] public section
public section
open Finset
attribute [local instance low] Classical.propDecidable
open ThreeFlow
open SixFlow
variable {V E : Type*} [Fintype V]
open ThreeFlow.Inst
variable {I : Inst V E} {A : Finset V} {a : V}
namespace ThreeFlow.Inst
theorem _root_.solution (hAW : A ⊆ I.W) : I.z ∉ A := fun h => (mem_W.mp (hAW h)).1 rfl
end ThreeFlow.Inst
