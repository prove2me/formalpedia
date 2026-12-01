-- Prove2me | solution 1 for SixFlow.MG.ins_mono
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T21:57:58.964174+00:00
-- url     : https://prove2.me/submissions/a0c66c09-ef9d-48d7-826a-8715d970f722

module
public import Mathlib
public import Definitions.hex_86.hex_00.Def_ThreeFlowLib_SixFlowMG
public import Theorems.hex_87.hex_21.Thm_SixFlow_MG_mem_ins

set_option autoImplicit true
@[expose] public section
public section
open Finset SimpleGraph
attribute [local instance low] Classical.propDecidable
open SixFlow
open SixFlow.MG
variable {V E : Type*} [Fintype V] {A : Type*} [AddCommGroup A] (M : MG V E)
variable {M}
namespace SixFlow.MG
theorem _root_.solution {T T' : Finset V} (h : T ⊆ T') : M.ins T ⊆ M.ins T' := by
  intro e he
  rw [mem_ins] at he ⊢
  exact ⟨he.1, h he.2.1, h he.2.2⟩
end SixFlow.MG
