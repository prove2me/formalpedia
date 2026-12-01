-- Prove2me | solution 1 for ThreeFlow.Ends.crosses_iff
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T22:22:46.294284+00:00
-- url     : https://prove2.me/submissions/57e1fb67-3249-49d5-8ce6-94221bc73666

module
public import Definitions.hex_a5.hex_5c.Def_ThreeFlowLib_ThreeFlowMove
public import Definitions.hex_69.hex_a0.Def_ThreeFlowLib_ThreeFlowLift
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
variable {M : MG V E} {e : E} {a b : V}
namespace ThreeFlow
namespace Ends
theorem _root_.solution (h : Ends M e a b) (A : Finset V) :
    Crosses M A e ↔ (a ∈ A ∧ b ∉ A) ∨ (a ∉ A ∧ b ∈ A) := by
  unfold Crosses
  rcases h.2 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2] <;> simp only [h.1, true_and] <;> tauto
end Ends
end ThreeFlow
