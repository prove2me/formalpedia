-- Prove2me | solution 1 for ThreeFlow.Inst.five_choice
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T22:49:00.695692+00:00
-- url     : https://prove2.me/submissions/34d65022-d893-4afb-b280-f983a57e9af1

module
public import Definitions.hex_54.hex_1a.Def_ThreeFlowLib_ThreeFlowSix
public import Definitions.hex_bc.hex_6e.Def_ThreeFlowLib_ThreeFlowFive
public import Theorems.hex_29.hex_36.Thm_ThreeFlow_Inst_not_mem_of_sub_erase
public import Theorems.hex_c0.hex_03.Thm_ThreeFlow_Inst_five_t_ge
public import Theorems.hex_85.hex_6c.Thm_P2M_ThreeFlow_Inst_five_W__7214e7e3c1fa
public import Theorems.hex_2c.hex_e5.Thm_ThreeFlow_Inst_exists_max_dang
public import Theorems.hex_38.hex_b8.Thm_ThreeFlow_Inst_five_core
public import Theorems.hex_b5.hex_5d.Thm_ThreeFlow_Ends_symm
public import Theorems.hex_70.hex_38.Thm_ThreeFlow_Inst_contrRoot_z
public import Theorems.hex_cb.hex_a4.Thm_ThreeFlow_Inst_contrW_z
public import Theorems.hex_ad.hex_83.Thm_ThreeFlow_Inst_flip_M
public import Theorems.hex_0b.hex_46.Thm_ThreeFlow_Inst_flip_S
public import Theorems.hex_c1.hex_7d.Thm_ThreeFlow_Inst_flip_z
public import Theorems.hex_06.hex_5d.Thm_ThreeFlow_Inst_forty_z
public import Theorems.hex_3d.hex_1c.Thm_ThreeFlow_Inst_other_mem_W
public import Theorems.hex_fe.hex_f6.Thm_ThreeFlow_ends_other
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
include hI hR htype hx hdx hβx
namespace ThreeFlow.Inst
theorem _root_.solution (hN : (wEdges I x).card = 4) (hdW : I.d I.W = 5) (hbW : I.bs I.W = 1) :
    ∃ q1 ∈ wEdges I x, ∃ q2 ∈ wEdges I x, q1 ≠ q2 ∧ ∀ B ⊆ I.W.erase x, other I.M x q1 ∈ B →
      other I.M x q2 ∈ B → B ≠ I.W.erase x →
        ¬ ((I.d B = 6 ∧ I.bs B = 0) ∨ (I.d B = 7 ∧ I.bs B = -1)) := by
  have hW' := five_W' hI hx hdx hβx hN hdW hbW
  obtain ⟨q1, hq1⟩ : (wEdges I x).Nonempty := by
    rw [← card_pos, hN]
    norm_num
  have h3 : ((wEdges I x).erase q1).card = 3 := by
    rw [card_erase_of_mem hq1, hN]
  obtain ⟨q2, q3, q4, h23, h24, h34, hE⟩ := card_eq_three.mp h3
  have hmemE : ∀ q, q ∈ (wEdges I x).erase q1 → q ∈ wEdges I x ∧ q ≠ q1 :=
    fun q hq => ⟨mem_of_mem_erase hq, ne_of_mem_erase hq⟩
  have m2 := hmemE q2 (by rw [hE]; simp)
  have m3 := hmemE q3 (by rw [hE]; simp)
  have m4 := hmemE q4 (by rw [hE]; simp)
  have hcut : ∀ q ∈ wEdges I x, q ∈ I.M.cut {x} := fun q hq => (mem_filter.mp hq).1
  have hW'mem : ∀ q ∈ wEdges I x, other I.M x q ∈ I.W.erase x := fun q hq =>
    mem_erase.mpr ⟨(ends_other (hcut q hq)).2, other_mem_W hI (hcut q hq) (mem_filter.mp hq).2⟩
  by_contra hcon
  have hj : ∀ q ∈ wEdges I x, q ≠ q1 →
      ∃ B, Dang I x B ∧ other I.M x q1 ∈ B ∧ other I.M x q ∈ B := by
    intro q hq hne
    by_contra hno
    refine hcon ⟨q1, hq1, q, hq, Ne.symm hne, fun B hBW h1 h2 hBne hD => hno ?_⟩
    exact ⟨B, ⟨hBW, hBne, hD⟩, h1, h2⟩
  obtain ⟨B2, hB2, h12, h22, hm2⟩ := exists_max_dang (hj q2 m2.1 m2.2)
  obtain ⟨B3, hB3, h13, h33, hm3⟩ := exists_max_dang (hj q3 m3.1 m3.2)
  obtain ⟨B4, hB4, h14, h44, hm4⟩ := exists_max_dang (hj q4 m4.1 m4.2)
  have hxY : ∀ Y ⊆ I.W.erase x, x ∉ Y := fun Y hY => not_mem_of_sub_erase hY
  have hall : ∀ q ∈ wEdges I x, q = q1 ∨ q = q2 ∨ q = q3 ∨ q = q4 := by
    intro q hq
    by_cases h : q = q1
    · exact Or.inl h
    · have : q ∈ (wEdges I x).erase q1 := mem_erase.mpr ⟨h, hq⟩
      rw [hE] at this
      simp only [mem_insert, mem_singleton] at this
      tauto
  refine five_core hI hR htype hx hdx hβx hW' (hW'mem q2 m2.1) (hW'mem q3 m3.1) (hW'mem q4 m4.1)
    ?_ ?_ ?_ hB2 hB3 hB4 h12 h13 h14 h22 h33 h44 hm2 hm3 hm4
  · have := five_t_ge (I := I) (x := x) (Y := {other I.M x q1})
      (by rw [mem_singleton]; exact (ends_other (hcut q1 hq1)).2.symm) {q1}
      (singleton_subset_iff.mpr (hcut q1 hq1)) (by simp)
    simpa using this
  · intro Y hY a1 a2 a3 a4
    rw [← hN]
    refine five_t_ge (hxY Y hY) _ (filter_subset _ _) fun q hq => ?_
    rcases hall q hq with rfl | rfl | rfl | rfl <;> assumption
  · intro Y hY a1 h
    have key : ∀ q q' : E, q ∈ wEdges I x → q' ∈ wEdges I x → q ≠ q1 → q' ≠ q1 → q ≠ q' →
        other I.M x q ∈ Y → other I.M x q' ∈ Y → 3 ≤ ebtw I.M {x} Y := by
      intro q q' hq hq' hne hne' hqq' hqY hq'Y
      have hc : ({q1, q, q'} : Finset E).card = 3 :=
        card_eq_three.mpr ⟨q1, q, q', Ne.symm hne, Ne.symm hne', hqq', rfl⟩
      rw [← hc]
      refine five_t_ge (hxY Y hY) _ ?_ ?_
      · intro e he
        simp only [mem_insert, mem_singleton] at he
        rcases he with rfl | rfl | rfl
        · exact hcut _ hq1
        · exact hcut _ hq
        · exact hcut _ hq'
      · intro e he
        simp only [mem_insert, mem_singleton] at he
        rcases he with rfl | rfl | rfl <;> assumption
    rcases h with ⟨h2, h3⟩ | ⟨h2, h4⟩ | ⟨h3, h4⟩
    · exact key q2 q3 m2.1 m3.1 m2.2 m3.2 h23 h2 h3
    · exact key q2 q4 m2.1 m4.1 m2.2 m4.2 h24 h2 h4
    · exact key q3 q4 m3.1 m4.1 m3.2 m4.2 h34 h3 h4
end ThreeFlow.Inst
