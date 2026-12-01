-- Prove2me | solution 1 for ThreeFlow.Inst.five_third
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T22:45:50.203044+00:00
-- url     : https://prove2.me/submissions/ebf0ae59-5e32-4d6f-a328-3988fae91a29

module
public import Definitions.hex_54.hex_1a.Def_ThreeFlowLib_ThreeFlowSix
public import Definitions.hex_bc.hex_6e.Def_ThreeFlowLib_ThreeFlowFive
public import Theorems.hex_56.hex_b3.Thm_ThreeFlow_five_third_arith
public import Theorems.hex_64.hex_28.Thm_ThreeFlow_not_roomy_five
public import Theorems.hex_0a.hex_44.Thm_ThreeFlow_Inst_bs_inter_union
public import Theorems.hex_9a.hex_5a.Thm_ThreeFlow_Inst_ne_W_of_not_mem
public import Theorems.hex_29.hex_36.Thm_ThreeFlow_Inst_not_mem_of_sub_erase
public import Theorems.hex_63.hex_8b.Thm_ThreeFlow_Inst_fine_of_erase
public import Theorems.hex_b5.hex_5d.Thm_ThreeFlow_Ends_symm
public import Theorems.hex_70.hex_38.Thm_ThreeFlow_Inst_contrRoot_z
public import Theorems.hex_cb.hex_a4.Thm_ThreeFlow_Inst_contrW_z
public import Theorems.hex_e1.hex_44.Thm_ThreeFlow_Inst_eq_singleton_of_card
public import Theorems.hex_ad.hex_83.Thm_ThreeFlow_Inst_flip_M
public import Theorems.hex_0b.hex_46.Thm_ThreeFlow_Inst_flip_S
public import Theorems.hex_c1.hex_7d.Thm_ThreeFlow_Inst_flip_z
public import Theorems.hex_06.hex_5d.Thm_ThreeFlow_Inst_forty_z
public import Theorems.hex_72.hex_22.Thm_ThreeFlow_cut_card_submod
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
include hR htype hx
namespace ThreeFlow.Inst
theorem _root_.solution {X B : Finset V} (hXW : X ⊆ I.W.erase x) (hX2 : 2 ≤ X.card) (hXd : I.d X = 6)
    (hXb : I.bs X = 0) (hB : Dang I x B) {a : V} (haX : a ∈ X) (haB : a ∈ B)
    (hU : X ∪ B ≠ I.W.erase x) (hmax : Dang I x (X ∪ B) → X ⊆ B) :
    X ⊆ B ∨ (X ∩ B = {a} ∧ I.d {a} = 5) := by
  have hUW : X ∪ B ⊆ I.W.erase x := union_subset hXW hB.1
  by_cases hD : DangV (I.d (X ∪ B)) (I.bs (X ∪ B))
  · exact Or.inl (hmax ⟨hUW, hU, hD⟩)
  right
  have hZne : (X ∩ B).Nonempty := ⟨a, mem_inter.mpr ⟨haX, haB⟩⟩
  have hZF := fine_of_erase hR htype hx (inter_subset_left.trans hXW) hZne
  have hYR := hR _ (hUW.trans (erase_subset _ _)) (hX2.trans (card_le_card subset_union_left))
    (ne_W_of_not_mem hx (not_mem_of_sub_erase hUW))
  have hsub := cut_card_submod I.M X B
  have hb := bs_inter_union I X B
  rw [hXb, zero_add] at hb
  simp only [d] at hXd
  rw [hXd] at hsub
  have h5 := five_third_arith (e := ebtw I.M (X \ B) (B \ X)) hsub hb.symm hB.2.2 hYR hD hZF
  by_cases hc : 2 ≤ (X ∩ B).card
  · have := hR _ (inter_subset_left.trans (hXW.trans (erase_subset _ _))) hc
      (ne_W_of_not_mem hx (not_mem_of_sub_erase (inter_subset_left.trans hXW)))
    rw [show I.d (X ∩ B) = 5 from h5] at this
    exact absurd this not_roomy_five
  · have hZ := eq_singleton_of_card hZne hc (mem_inter.mpr ⟨haX, haB⟩)
    refine ⟨hZ, ?_⟩
    rw [← hZ]
    exact h5
end ThreeFlow.Inst
