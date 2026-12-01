-- Prove2me | solution 1 for ThreeFlow.Inst.Ends.mem_S
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T22:30:32.296153+00:00
-- url     : https://prove2.me/submissions/9facde57-c705-4ac0-9b24-6b609e833b26

module
public import Definitions.hex_69.hex_a0.Def_ThreeFlowLib_ThreeFlowLift
public import Definitions.hex_7f.hex_ea.Def_ThreeFlowLib_ThreeFlowForty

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
namespace ThreeFlow.Inst
namespace Ends
theorem _root_.solution (hI : I.Good) {e : E} {x y : V} (h : Ends I.M e x y) : x ∈ I.S ∧ y ∈ I.S := by
  obtain ⟨h1, h2⟩ := hI.ends e h.1
  rcases h.2 with ⟨h3, h4⟩ | ⟨h3, h4⟩
  · exact ⟨h3 ▸ h1, h4 ▸ h2⟩
  · exact ⟨h4 ▸ h2, h3 ▸ h1⟩
end Ends
end ThreeFlow.Inst
