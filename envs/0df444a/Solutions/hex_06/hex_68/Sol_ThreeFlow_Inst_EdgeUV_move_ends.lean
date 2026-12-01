-- Prove2me | solution 1 for ThreeFlow.Inst.EdgeUV.move_ends
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T22:19:05.451088+00:00
-- url     : https://prove2.me/submissions/42172cf5-45c1-4a88-9a77-e0a5e5b2037e

module
public import Definitions.hex_81.hex_90.Def_ThreeFlowLib_ThreeFlowTight
public import Definitions.hex_a5.hex_5c.Def_ThreeFlowLib_ThreeFlowMove
public import Theorems.hex_70.hex_38.Thm_ThreeFlow_Inst_contrRoot_z
public import Theorems.hex_cb.hex_a4.Thm_ThreeFlow_Inst_contrW_z
attribute [local simp] ThreeFlow.Inst.contrRoot_z
attribute [local simp] ThreeFlow.Inst.contrW_z



set_option autoImplicit true
@[expose] public section
public section
open Finset
attribute [local instance low] Classical.propDecidable
open ThreeFlow
open SixFlow
variable {V E : Type*} [Fintype V]
open ThreeFlow.Inst
variable {I : Inst V E} {e : E} {u v : V} {s : ZMod 3}
namespace ThreeFlow.Inst
namespace EdgeUV
theorem _root_.solution (h : EdgeUV I e u v) :
    ((moveEnd I.M e u I.z).src e = I.z ∧ (moveEnd I.M e u I.z).tgt e = v) ∨
      ((moveEnd I.M e u I.z).src e = v ∧ (moveEnd I.M e u I.z).tgt e = I.z) := by
  simp only [moveEnd, Function.update_self]
  rcases h.ends with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · left
    simp [h1, h2, h.ne.symm]
  · right
    simp [h1, h2, h.ne.symm]
end EdgeUV
end ThreeFlow.Inst
