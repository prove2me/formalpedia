-- Prove2me | solution 1 for ThreeFlow.Inst.other_mem_W
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T22:39:04.883338+00:00
-- url     : https://prove2.me/submissions/f9e8d026-9d9a-4e7b-8400-be3ed9951104

module
public import Definitions.hex_a3.hex_b7.Def_ThreeFlowLib_ThreeFlowCount
public import Definitions.hex_54.hex_1a.Def_ThreeFlowLib_ThreeFlowSix
public import Theorems.hex_2e.hex_29.Thm_ThreeFlow_Inst_Ends_mem_S
public import Theorems.hex_a8.hex_e9.Thm_ThreeFlow_Inst_mem_W
public import Theorems.hex_fe.hex_f6.Thm_ThreeFlow_ends_other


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
theorem _root_.solution (hI : I.Good) {x : V} {e : E} (he : e ∈ I.M.cut {x})
    (hz : other I.M x e ≠ I.z) : other I.M x e ∈ I.W :=
  mem_W.mpr ⟨hz, (Ends.mem_S hI (ends_other he).1).2⟩
end ThreeFlow.Inst
