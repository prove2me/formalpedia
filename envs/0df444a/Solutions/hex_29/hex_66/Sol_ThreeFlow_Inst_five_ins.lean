-- Prove2me | solution 1 for ThreeFlow.Inst.five_ins
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T22:43:33.945647+00:00
-- url     : https://prove2.me/submissions/9da4a9a1-c9ce-48b1-9080-4ab0e774d9f6

module
public import Definitions.hex_54.hex_1a.Def_ThreeFlowLib_ThreeFlowSix
public import Definitions.hex_bc.hex_6e.Def_ThreeFlowLib_ThreeFlowFive
public import Theorems.hex_29.hex_36.Thm_ThreeFlow_Inst_not_mem_of_sub_erase
public import Theorems.hex_70.hex_38.Thm_ThreeFlow_Inst_contrRoot_z
public import Theorems.hex_cb.hex_a4.Thm_ThreeFlow_Inst_contrW_z
public import Theorems.hex_ad.hex_83.Thm_ThreeFlow_Inst_flip_M
public import Theorems.hex_0b.hex_46.Thm_ThreeFlow_Inst_flip_S
public import Theorems.hex_c1.hex_7d.Thm_ThreeFlow_Inst_flip_z
public import Theorems.hex_06.hex_5d.Thm_ThreeFlow_Inst_forty_z
public import Theorems.hex_bc.hex_f6.Thm_ThreeFlow_cut_card_insert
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
open ThreeFlow.Inst
variable {I : Inst V E}
variable (hI : I.Good) (hR : I.NoTight)
  (htype : ∀ w ∈ I.W, (I.d {w} = 5 ∧ I.β w = 1) ∨ (I.d {w} = 6 ∧ I.β w = -1))
  {x : V} (hx : x ∈ I.W) (hdx : I.d {x} = 5) (hβx : I.β x = 1)
include hR hx hdx hβx
namespace ThreeFlow.Inst
theorem _root_.solution {Y : Finset V} (hYW : Y ⊆ I.W.erase x) (hY : Y.Nonempty)
    (hYne : Y ≠ I.W.erase x) :
    ∃ D' t : ℕ, D' + 2 * t = 5 + I.d Y ∧ t = ebtw I.M {x} Y ∧ Roomy D' (I.bs Y + 1) := by
  have hxY : x ∉ Y := not_mem_of_sub_erase hYW
  have hins := cut_card_insert I.M Y hxY
  obtain ⟨w, hw⟩ : ∃ w ∈ I.W.erase x, w ∉ Y := by
    by_contra hc
    push Not at hc
    exact hYne (subset_antisymm hYW hc)
  have hsub : insert x Y ⊆ I.W := insert_subset hx (hYW.trans (erase_subset _ _))
  have hc2 : 2 ≤ (insert x Y).card := by
    rw [card_insert_of_notMem hxY]
    have := hY.card_pos
    omega
  have hne : insert x Y ≠ I.W := by
    intro h
    have := mem_of_mem_erase hw.1
    rw [← h, mem_insert] at this
    rcases this with h' | h'
    · exact ne_of_mem_erase hw.1 h'
    · exact hw.2 h'
  have hr := hR _ hsub hc2 hne
  have hb : I.bs (insert x Y) = I.bs Y + 1 := by
    simp only [bs]
    rw [sum_insert hxY, hβx, add_comm]
  rw [hb] at hr
  refine ⟨I.d (insert x Y), _, ?_, rfl, hr⟩
  simp only [d] at hdx ⊢
  omega
end ThreeFlow.Inst
