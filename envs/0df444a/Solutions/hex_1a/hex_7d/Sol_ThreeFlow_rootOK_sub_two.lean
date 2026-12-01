-- Prove2me | solution 1 for ThreeFlow.rootOK_sub_two
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T22:02:44.74766+00:00
-- url     : https://prove2.me/submissions/39f58d18-3085-432c-9eca-80faedf075a2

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
theorem _root_.solution {d : ℕ} {b : ZMod 3} (h : RootOK d b) : RootOK (d - 2) b := by
  rcases h with h | ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> exact Or.inl (by omega)
end ThreeFlow
