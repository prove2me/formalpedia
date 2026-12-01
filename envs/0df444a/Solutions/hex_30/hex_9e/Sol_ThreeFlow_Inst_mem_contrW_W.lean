-- Prove2me | solution 1 for ThreeFlow.Inst.mem_contrW_W
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T22:12:11.537394+00:00
-- url     : https://prove2.me/submissions/8c5265dd-7e4d-4182-8342-1ad2dd4fb923

module
public import Definitions.hex_f9.hex_c9.Def_ThreeFlowLib_ThreeFlowDelete
public import Definitions.hex_92.hex_e2.Def_ThreeFlowLib_ThreeFlowContract
public import Theorems.hex_cb.hex_a4.Thm_ThreeFlow_Inst_contrW_z
public import Theorems.hex_a8.hex_e9.Thm_ThreeFlow_Inst_mem_W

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
variable {I : Inst V E} {A : Finset V} {a : V}
namespace ThreeFlow.Inst
theorem _root_.solution (ha : a ∈ A) (hAW : A ⊆ I.W) {v : V} :
    v ∈ (I.contrW A a).W ↔ v = a ∨ (v ∈ I.W ∧ v ∉ A) := by
  have haz : a ≠ I.z := (mem_W.mp (hAW ha)).1
  simp only [W, contrW, mem_erase, mem_insert, mem_sdiff]
  constructor
  · rintro ⟨hz, rfl | ⟨hS, hA⟩⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨⟨hz, hS⟩, hA⟩
  · rintro (rfl | ⟨⟨hz, hS⟩, hA⟩)
    · exact ⟨haz, Or.inl rfl⟩
    · exact ⟨hz, Or.inr ⟨hS, hA⟩⟩
end ThreeFlow.Inst
