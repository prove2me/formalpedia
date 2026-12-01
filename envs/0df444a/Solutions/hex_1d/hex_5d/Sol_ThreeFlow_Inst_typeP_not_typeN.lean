-- Prove2me | solution 1 for ThreeFlow.Inst.typeP_not_typeN
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T22:47:59.740914+00:00
-- url     : https://prove2.me/submissions/fb3987db-bb71-41ce-8367-7a19ce0d2f14

module
public import Definitions.hex_bc.hex_6e.Def_ThreeFlowLib_ThreeFlowFive
public import Definitions.hex_bb.hex_76.Def_ThreeFlowLib_ThreeFlowStuck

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
theorem _root_.solution {d : ℕ} {b : ZMod 3} (hP : TypeP d b) (hN : TypeN d b) : False := by
  unfold TypeP TypeN at *
  rcases hP with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> revert hN <;> decide
end ThreeFlow.Inst
