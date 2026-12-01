-- Prove2me | solution 1 for ThreeFlow.cut_sdiff_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T22:37:15.703782+00:00
-- url     : https://prove2.me/submissions/543dccc5-9c1f-4fc4-9b7e-88f7e3a93fa3

module
public import Definitions.hex_7c.hex_47.Def_ThreeFlowLib_ThreeFlowAbsorb
public import Definitions.hex_a3.hex_b7.Def_ThreeFlowLib_ThreeFlowCount
public import Theorems.hex_fb.hex_83.Thm_SixFlow_MG_mem_cut
public import Theorems.hex_64.hex_31.Thm_ThreeFlow_Ends_mem_cut
public import Theorems.hex_70.hex_38.Thm_ThreeFlow_Inst_contrRoot_z
public import Theorems.hex_cb.hex_a4.Thm_ThreeFlow_Inst_contrW_z
public import Theorems.hex_ad.hex_83.Thm_ThreeFlow_Inst_flip_M
public import Theorems.hex_0b.hex_46.Thm_ThreeFlow_Inst_flip_S
public import Theorems.hex_c1.hex_7d.Thm_ThreeFlow_Inst_flip_z
public import Theorems.hex_06.hex_5d.Thm_ThreeFlow_Inst_forty_z
attribute [local simp] ThreeFlow.Inst.contrRoot_z
attribute [local simp] ThreeFlow.Inst.contrW_z
attribute [local simp] ThreeFlow.Inst.flip_M
attribute [local simp] ThreeFlow.Inst.flip_S
attribute [local simp] ThreeFlow.Inst.flip_z
attribute [local simp] ThreeFlow.Inst.forty_z



set_option autoImplicit true
@[expose] public section
public section
open Finset
attribute [local instance low] Classical.propDecidable
open ThreeFlow
open SixFlow
variable {V E : Type*} [Fintype V]
namespace ThreeFlow
theorem _root_.solution (M : MG V E) {C W : Finset V} (hC : C ⊆ W) :
    (M.cut (W \ C)).card ≤ (M.cut C).card + (M.cut W).card := by
  refine (card_le_card ?_).trans (card_union_le _ _)
  intro e he
  rw [MG.mem_cut] at he
  rw [mem_union, MG.mem_cut, MG.mem_cut]
  obtain ⟨ha, h⟩ := he
  simp only [mem_sdiff] at h
  by_cases h1 : M.src e ∈ C <;> by_cases h2 : M.tgt e ∈ C <;> by_cases h3 : M.src e ∈ W <;>
    by_cases h4 : M.tgt e ∈ W <;> simp_all
end ThreeFlow
