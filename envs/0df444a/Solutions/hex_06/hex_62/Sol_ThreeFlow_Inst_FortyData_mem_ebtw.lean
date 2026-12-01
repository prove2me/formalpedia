-- Prove2me | solution 1 for ThreeFlow.Inst.FortyData.mem_ebtw
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T22:32:26.918475+00:00
-- url     : https://prove2.me/submissions/f5075951-c4a6-49bc-bb35-30907edbad83

module
public import Definitions.hex_69.hex_a0.Def_ThreeFlowLib_ThreeFlowLift
public import Definitions.hex_7f.hex_ea.Def_ThreeFlowLib_ThreeFlowForty
public import Theorems.hex_06.hex_5d.Thm_ThreeFlow_Inst_forty_z
public import Theorems.hex_70.hex_38.Thm_ThreeFlow_Inst_contrRoot_z
public import Theorems.hex_cb.hex_a4.Thm_ThreeFlow_Inst_contrW_z
attribute [local simp] ThreeFlow.Inst.contrRoot_z
attribute [local simp] ThreeFlow.Inst.contrW_z


attribute [local simp] ThreeFlow.Inst.forty_z

set_option autoImplicit true
@[expose] public section
public section
open Finset
attribute [local instance low] Classical.propDecidable
open ThreeFlow
open SixFlow
variable {V E : Type*} [Fintype V]
open ThreeFlow.Inst
variable {I : Inst V E} {u a1 b1 a2 b2 : V} {p1 q1 p2 q2 : E}
open ThreeFlow.Inst.FortyData
variable (hF : FortyData I u p1 q1 a1 b1 p2 q2 a2 b2)
include hF
namespace ThreeFlow.Inst.FortyData
theorem _root_.solution {e : E} {x : V} (h : Ends I.M e u x) {B : Finset V} (hx : x ∈ B) :
    e ∈ I.M.act.filter fun e => (I.M.src e ∈ ({u} : Finset V) ∧ I.M.tgt e ∈ B) ∨
      (I.M.src e ∈ B ∧ I.M.tgt e ∈ ({u} : Finset V)) := by
  refine mem_filter.mpr ⟨h.1, ?_⟩
  rcases h.2 with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · left
    simp [h1, h2, hx]
  · right
    simp [h1, h2, hx]
end ThreeFlow.Inst.FortyData
