-- Prove2me | solution 1 for ThreeFlow.Inst.five_pair
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T22:45:49.68529+00:00
-- url     : https://prove2.me/submissions/afb0f6e7-7d84-46d6-b412-96cd0213864d

module
public import Definitions.hex_54.hex_1a.Def_ThreeFlowLib_ThreeFlowSix
public import Definitions.hex_bc.hex_6e.Def_ThreeFlowLib_ThreeFlowFive
public import Theorems.hex_f6.hex_95.Thm_ThreeFlow_five_pair_arith
public import Theorems.hex_64.hex_28.Thm_ThreeFlow_not_roomy_five
public import Theorems.hex_78.hex_28.Thm_ThreeFlow_Inst_bs_singleton
public import Theorems.hex_0a.hex_44.Thm_ThreeFlow_Inst_bs_inter_union
public import Theorems.hex_9a.hex_5a.Thm_ThreeFlow_Inst_ne_W_of_not_mem
public import Theorems.hex_29.hex_36.Thm_ThreeFlow_Inst_not_mem_of_sub_erase
public import Theorems.hex_63.hex_8b.Thm_ThreeFlow_Inst_fine_of_erase
public import Theorems.hex_29.hex_66.Thm_ThreeFlow_Inst_five_ins
public import Theorems.hex_b5.hex_5d.Thm_ThreeFlow_Ends_symm
public import Theorems.hex_e1.hex_44.Thm_ThreeFlow_Inst_eq_singleton_of_card
public import Theorems.hex_72.hex_22.Thm_ThreeFlow_cut_card_submod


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
include hI hR htype hx hdx hβx
namespace ThreeFlow.Inst
theorem _root_.solution {B B' : Finset V} (hB : Dang I x B) (hB' : Dang I x B') {a : V} (haB : a ∈ B)
    (haB' : a ∈ B') (hU : B ∪ B' ≠ I.W.erase x)
    (hU7 : ¬ (I.d (B ∪ B') = 7 ∧ I.bs (B ∪ B') = -1)) (ht : 3 ≤ ebtw I.M {x} (B ∪ B')) :
    (2 ≤ (B ∩ B').card ∧ I.d (B ∩ B') = 6 ∧ I.bs (B ∩ B') = 0 ∧ I.d B = 7 ∧ I.d B' = 7) ∨
      (B ∩ B' = {a} ∧ I.d {a} = 5) := by
  have hZne : (B ∩ B').Nonempty := ⟨a, mem_inter.mpr ⟨haB, haB'⟩⟩
  have hZF := fine_of_erase hR htype hx (inter_subset_left.trans hB.1) hZne
  have hUW : B ∪ B' ⊆ I.W.erase x := union_subset hB.1 hB'.1
  have hYne : (B ∪ B').Nonempty := hZne.mono inter_subset_union
  have hYF := fine_of_erase hR htype hx hUW hYne
  obtain ⟨D', t, h1, rfl, h3⟩ := five_ins hR hx hdx hβx hUW hYne hU
  have hsub := cut_card_submod I.M B B'
  have hb := bs_inter_union I B B'
  have haW : a ∈ I.W := mem_of_mem_erase (hB.1 haB)
  rcases five_pair_arith (e := ebtw I.M (B \ B') (B' \ B)) hsub hb.symm hB.2.2 hB'.2.2 hZF hYF
    hU7 ⟨D', _, h1, ht, h3⟩ with ⟨h6, h0, h7, h7'⟩ | h5
  · left
    refine ⟨?_, h6, h0, h7, h7'⟩
    by_contra hc
    have hZ := eq_singleton_of_card hZne hc (mem_inter.mpr ⟨haB, haB'⟩)
    have h6' : I.d (B ∩ B') = 6 := h6
    rw [hZ] at h0 h6'
    rw [bs_singleton] at h0
    rcases htype a haW with h | h
    · rw [h.1] at h6'
      exact absurd h6' (by decide)
    · rw [h.2] at h0
      exact absurd h0 (by decide)
  · right
    by_cases hc : 2 ≤ (B ∩ B').card
    · have := hR _ (inter_subset_left.trans (hB.1.trans (erase_subset _ _))) hc
        (ne_W_of_not_mem hx (not_mem_of_sub_erase (inter_subset_left.trans hB.1)))
      rw [show I.d (B ∩ B') = 5 from h5] at this
      exact absurd this not_roomy_five
    · have hZ := eq_singleton_of_card hZne hc (mem_inter.mpr ⟨haB, haB'⟩)
      refine ⟨hZ, ?_⟩
      rw [← hZ]
      exact h5
end ThreeFlow.Inst
