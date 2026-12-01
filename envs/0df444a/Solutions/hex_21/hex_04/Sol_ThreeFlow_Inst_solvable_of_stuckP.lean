-- Prove2me | solution 1 for ThreeFlow.Inst.solvable_of_stuckP
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T22:50:05.95016+00:00
-- url     : https://prove2.me/submissions/871c8c7f-9900-4ecb-b644-10e5f027cec6

module
public import Definitions.hex_bc.hex_6e.Def_ThreeFlowLib_ThreeFlowFive
public import Definitions.hex_bb.hex_76.Def_ThreeFlowLib_ThreeFlowStuck
public import Theorems.hex_fb.hex_e3.Thm_ThreeFlow_type_acc
public import Theorems.hex_3f.hex_fa.Thm_ThreeFlow_root_five_arith
public import Theorems.hex_e0.hex_06.Thm_ThreeFlow_Inst_exists_wEdge
public import Theorems.hex_85.hex_6c.Thm_P2M_ThreeFlow_Inst_five_W__7214e7e3c1fa
public import Theorems.hex_fb.hex_83.Thm_SixFlow_MG_mem_cut
public import Theorems.hex_8b.hex_39.Thm_ThreeFlow_Ends_eq_or_eq
public import Theorems.hex_1f.hex_b4.Thm_ThreeFlow_Ends_kappa_swap
public import Theorems.hex_64.hex_31.Thm_ThreeFlow_Ends_mem_cut
public import Theorems.hex_b5.hex_5d.Thm_ThreeFlow_Ends_symm
public import Theorems.hex_2e.hex_29.Thm_ThreeFlow_Inst_Ends_mem_S
public import Theorems.hex_fc.hex_d3.Thm_ThreeFlow_Inst_bs_W
public import Theorems.hex_29.hex_5f.Thm_ThreeFlow_Inst_card_filter_eq_le_one
public import Theorems.hex_70.hex_38.Thm_ThreeFlow_Inst_contrRoot_z
public import Theorems.hex_cb.hex_a4.Thm_ThreeFlow_Inst_contrW_z
public import Theorems.hex_45.hex_55.Thm_ThreeFlow_Inst_d_W
public import Theorems.hex_19.hex_6a.Thm_ThreeFlow_Inst_five_choice
public import Theorems.hex_ad.hex_83.Thm_ThreeFlow_Inst_flip_M
public import Theorems.hex_0b.hex_46.Thm_ThreeFlow_Inst_flip_S
public import Theorems.hex_c1.hex_7d.Thm_ThreeFlow_Inst_flip_z
public import Theorems.hex_06.hex_5d.Thm_ThreeFlow_Inst_forty_z
public import Theorems.hex_a8.hex_e9.Thm_ThreeFlow_Inst_mem_W
public import Theorems.hex_3d.hex_1c.Thm_ThreeFlow_Inst_other_mem_W
public import Theorems.hex_c4.hex_52.Thm_ThreeFlow_Inst_six_choice
public import Theorems.hex_bc.hex_99.Thm_ThreeFlow_Inst_solvable_of_absorb
public import Theorems.hex_96.hex_26.Thm_ThreeFlow_Inst_solvable_of_flip1_delete
public import Theorems.hex_70.hex_ef.Thm_ThreeFlow_Inst_solvable_of_flip2_delete
public import Theorems.hex_13.hex_6e.Thm_ThreeFlow_bd_eq_sum_cut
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
namespace ThreeFlow.Inst
theorem _root_.solution (ih : I.IH) (hI : I.Good) (hR : I.NoTight) (hdig : I.NoDigon)
    (hW2 : 2 ≤ I.W.card)
    (htype : ∀ w ∈ I.W, (I.d {w} = 5 ∧ I.β w = 1) ∨ (I.d {w} = 6 ∧ I.β w = -1))
    (hout : ∀ u ∈ I.W, ∀ e ∈ I.M.cut {u}, e ∈ I.M.cut {I.z} → kappa I.M I.D u e = -1)
    (hndef : ¬ Deficient (I.d {I.z}) (I.β I.z)) : I.Solvable := by
  have hrootW : ∀ e ∈ I.M.cut {I.z}, other I.M I.z e ∈ I.W ∧ e ∈ I.M.cut {other I.M I.z e} ∧
      Ends I.M e (other I.M I.z e) I.z := by
    intro e he
    obtain ⟨hends, hne⟩ := ends_other he
    exact ⟨mem_W.mpr ⟨hne, (Ends.mem_S hI hends).2⟩, hends.symm.mem_cut hne, hends.symm⟩
  have hβ : I.β I.z = ((I.d {I.z} : ℕ) : ZMod 3) := by
    rw [← hI.D_bd, bd_eq_sum_cut]
    have : ∀ e ∈ I.M.cut {I.z}, kappa I.M I.D I.z e = 1 := by
      intro e he
      obtain ⟨hu, hcu, hends⟩ := hrootW e he
      rw [hends.symm.kappa_swap (ends_other he).2.symm, hout _ hu e hcu he, neg_neg]
    rw [sum_congr rfl this, sum_const, nsmul_eq_mul, mul_one]
    rfl
  obtain ⟨hdz, hβz⟩ := root_five_arith hI.root hndef hβ
  have hdW : I.d I.W = 5 := by rw [d_W hI, hdz]
  have hbW : I.bs I.W = 1 := by
    rw [bs_W hI, hβz]
    decide
  -- a root neighbour
  obtain ⟨e1, he1⟩ : (I.M.cut {I.z}).Nonempty := by
    rw [← card_pos]
    simp only [d] at hdz
    omega
  obtain ⟨hx, hcx, hends1⟩ := hrootW e1 he1
  set x := other I.M I.z e1
  have hxz : x ≠ I.z := (mem_W.mp hx).1
  set Rx := (I.M.cut {x}).filter fun e => other I.M x e = I.z
  have hRx : ∀ e ∈ Rx, Ends I.M e x I.z ∧ e ∈ I.M.cut {I.z} := by
    intro e he
    rw [mem_filter] at he
    have h := (ends_other he.1).1
    rw [he.2] at h
    exact ⟨h, h.symm.mem_cut (Ne.symm hxz)⟩
  have he1R : e1 ∈ Rx := by
    refine mem_filter.mpr ⟨hcx, ?_⟩
    have h := (ends_other hcx).1
    rcases Ends.eq_or_eq hends1 h.symm with h' | h'
    · exact absurd h' (ends_other hcx).2
    · exact h'
  have hsplit := card_filter_add_card_filter_not (s := I.M.cut {x})
    (fun e => other I.M x e = I.z)
  change Rx.card + (wEdges I x).card = I.d {x} at hsplit
  have hdx5 : 5 ≤ I.d {x} := by
    rcases htype x hx with h | h <;> omega
  obtain ⟨q, hq⟩ := exists_wEdge hI hW2 hx (by omega)
  have hqcut : q ∈ I.M.cut {x} := (mem_filter.mp hq).1
  have hv : other I.M x q ∈ I.W := other_mem_W hI hqcut (mem_filter.mp hq).2
  have hxv : x ≠ other I.M x q := (ends_other hqcut).2.symm
  have hk : ∀ e ∈ Rx, kappa I.M I.D x e = -1 := fun e he =>
    hout x hx e (mem_filter.mp he).1 (hRx e he).2
  by_cases h2 : 2 ≤ Rx.card
  · obtain ⟨f1, hf1, f2, hf2, hf12⟩ := one_lt_card.mp h2
    exact solvable_of_flip2_delete ih hI hR (by omega) hx hv hxv hf12 (hRx f1 hf1).1
      (hRx f2 hf2).1 (hk f1 hf1) (hk f2 hf2) (ends_other hqcut).1 (type_acc (htype x hx))
      (type_acc (htype _ hv))
  have h1 : Rx.card = 1 := by
    have := card_pos.mpr ⟨e1, he1R⟩
    omega
  rcases htype x hx with ⟨hdx, hβx⟩ | ⟨hdx, hβx⟩
  · -- `x` has type `(5, 1)`: absorb it
    obtain ⟨q1, hq1, q2, hq2, hq12, hdang⟩ :=
      five_choice hI hR htype hx hdx hβx (by omega) hdW hbW
    have hW' := five_W' hI hx hdx hβx (by omega) hdW hbW
    have hc1 : q1 ∈ I.M.cut {x} := (mem_filter.mp hq1).1
    have hc2 : q2 ∈ I.M.cut {x} := (mem_filter.mp hq2).1
    have ha1 := other_mem_W hI hc1 (mem_filter.mp hq1).2
    have ha2 := other_mem_W hI hc2 (mem_filter.mp hq2).2
    have ha12 : other I.M x q1 ≠ other I.M x q2 := by
      intro h
      have := card_filter_eq_le_one hdig hx ha1 (ends_other hc1).2.symm
      rw [card_le_one] at this
      exact hq12 (this q1 (mem_filter.mpr ⟨hc1, rfl⟩) q2 (mem_filter.mpr ⟨hc2, h.symm⟩))
    refine solvable_of_absorb ih hI hR hx hq12 (ends_other hc1).1 (ends_other hc2).1 ha1 ha2
      (ends_other hc1).2.symm (ends_other hc2).2.symm ha12 (hout x hx) ?_ hW'.1 hW'.2
      (type_acc (htype _ ha1)) (type_acc (htype _ ha2)) hdang
    rw [hβx, hdx]
    decide
  · -- `x` has type `(6, -1)`: flip its root edge and delete a suitable edge
    obtain ⟨q', hq', hdang⟩ := six_choice hI hR hdig hx hdx hβx (by omega) hdW hbW
    have hc' : q' ∈ I.M.cut {x} := (mem_filter.mp hq').1
    have hv' := other_mem_W hI hc' (mem_filter.mp hq').2
    refine solvable_of_flip1_delete ih hI hR (by omega) hx hv' (ends_other hc').2.symm
      (hRx e1 he1R).1 (hk e1 he1R) (ends_other hc').1 ?_ (type_acc (htype _ hv')) hdang
    rw [hdx, hβx]
    exact Or.inr (Or.inl ⟨rfl, by decide⟩)
end ThreeFlow.Inst
