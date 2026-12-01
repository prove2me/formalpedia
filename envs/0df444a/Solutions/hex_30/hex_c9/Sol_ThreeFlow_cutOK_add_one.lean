-- Prove2me | solution 1 for ThreeFlow.cutOK_add_one
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T22:02:19.192793+00:00
-- url     : https://prove2.me/submissions/662a4bcd-2162-43c7-81af-feef27379a1b

module
public import Definitions.hex_a1.hex_45.Def_ThreeFlowLib_ThreeFlowDefs
public import Definitions.hex_cb.hex_e2.Def_ThreeFlowLib_ThreeFlowInst

set_option autoImplicit true
@[expose] public section
public section
open Finset
attribute [local instance low] Classical.propDecidable
open ThreeFlow
open SixFlow
namespace ThreeFlow
theorem _root_.solution {d : ℕ} {b c : ZMod 3} (h : CutOK d b) (hc : c ≠ 0) :
    CutOK (d + 1) (b + c) := by
  rcases h with h | ⟨rfl, -⟩ | ⟨rfl, rfl⟩
  · exact Or.inl (by omega)
  · exact Or.inl (by omega)
  · exact Or.inr (Or.inl ⟨rfl, by simpa using hc⟩)
end ThreeFlow
