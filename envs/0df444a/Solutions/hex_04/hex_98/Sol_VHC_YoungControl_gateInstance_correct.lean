-- Prove2me | solution 1 for VHC.YoungControl.gateInstance_correct
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-03T17:10:59.773835+00:00
-- url     : https://prove2.me/submissions/1c731383-fe4c-42a3-a1a7-4e09c6357898

import Definitions.hex_1e.hex_6f.Def_VHC_IndependentMemberAdd
import Theorems.hex_32.hex_34.Thm_VHC_minCover_iff_gatedMaxIndependent

open VHC VHC.YoungControl Finset

private theorem gate_independent_iff {S L : Finset ℕ} (hSL : S ⊆ L)
    {E : List (ℕ × ℕ)} {v a b : ℕ} (ha : a ∉ L) (hb : b ∉ L) (J : Finset ℕ) :
    IsIndependent (insert a (insert b S)) (gateEdges L E v a b) J ↔
    IsIndependent (insert a (insert b S)) (gateEdges S E v a b) J := by
  have old {x : ℕ} (h : x ∈ insert a (insert b S)) (hx : x ∈ L) : x ∈ S := by
    simp only [mem_insert] at h
    rcases h with rfl | rfl | h
    · exact (ha hx).elim
    · exact (hb hx).elim
    · exact h
  constructor
  · rintro ⟨hs,hi⟩
    refine ⟨hs,?_⟩
    intro e he
    apply hi e
    simp only [gateEdges,List.mem_cons,List.mem_filter,decide_eq_true_eq] at he ⊢
    exact he.imp_right (fun h => h.imp_right (fun h => ⟨h.1,hSL h.2.1,hSL h.2.2⟩))
  · rintro ⟨hs,hi⟩
    refine ⟨hs,?_⟩
    rintro e he ⟨h1,h2⟩
    apply hi e _ ⟨h1,h2⟩
    simp only [gateEdges,List.mem_cons,List.mem_filter,decide_eq_true_eq] at he ⊢
    exact he.imp_right (fun h => h.imp_right (fun h =>
      ⟨h.1,old (hs h1) h.2.1,old (hs h2) h.2.2⟩))

theorem solution (x : MemberAddInput) :
    VCMemberAdd x ↔ ISMemberAdd (gateInstance x) := by
  rcases x with ⟨V,U,E,k,v⟩
  by_cases good : Loopless E ∧ v ∈ V
  · let L := (V ++ U).toFinset
    let a := gateVertex V U
    have low {n : ℕ} (hn : n ∈ L) : n < a := by
      have := List.le_sum_of_mem (List.mem_toFinset.mp hn)
      exact Nat.lt_succ_of_le this
    have ha : a ∉ L := fun h => (Nat.lt_irrefl a) (low h)
    have hb : a+1 ∉ L := fun h => by have := low h; omega
    have hvL : v ∈ L := List.mem_toFinset.mpr (List.mem_append_left _ good.2)
    have hlo : Loopless (gateEdges L E v a (a+1)) := by
      intro e he
      simp only [gateEdges,List.mem_cons,List.mem_filter,decide_eq_true_eq] at he
      rcases he with rfl | rfl | ⟨he,_⟩
      · exact Nat.ne_of_lt (Nat.lt_succ_self _)
      · exact (low hvL).ne'
      · exact good.1 e he
    have hg : (∀ e ∈ E, e.1 ≠ e.2) ∧ v ∈ V := good
    simp only [gateInstance, if_pos hg]
    simp only [VCMemberAdd, ISMemberAdd, List.mem_cons, List.toFinset_cons, eq_self,
      true_or, true_and, good.1, good.2]
    change (∃ W, W ⊆ U.toFinset ∧ W.card ≤ k ∧ InMinVertexCover (V.toFinset ∪ W) E v) ↔
      Loopless (gateEdges L E v a (a+1)) ∧ ∃ W, W ⊆ U.toFinset ∧ W.card ≤ k ∧
        InMaxIndependent (insert a (insert (a+1) V.toFinset) ∪ W) (gateEdges L E v a (a+1)) a
    rw [and_iff_right hlo]
    apply exists_congr
    intro W
    apply and_congr_right
    intro hw
    apply and_congr_right
    intro _
    let S := V.toFinset ∪ W
    have hSL : S ⊆ L := by
      intro i hi
      rcases mem_union.mp hi with h | h
      · exact List.mem_toFinset.mpr (List.mem_append_left _ (List.mem_toFinset.mp h))
      · exact List.mem_toFinset.mpr (List.mem_append_right _ (List.mem_toFinset.mp (hw h)))
    have h := minCover_iff_gatedMaxIndependent S E v a (a+1)
      (mem_union_left _ (List.mem_toFinset.mpr good.2)) (fun h => ha (hSL h))
      (fun h => hb (hSL h)) (Nat.ne_of_lt (Nat.lt_succ_self _))
    rw [insert_union,insert_union]
    refine h.trans ?_
    change InMaxIndependent (insert a (insert (a+1) S)) (gateEdges S E v a (a+1)) a ↔
      InMaxIndependent (insert a (insert (a+1) S)) (gateEdges L E v a (a+1)) a
    have eqv := fun J => @gate_independent_iff S L hSL E v a (a+1) ha hb J
    constructor
    · rintro ⟨I, hi, hm, hbest⟩
      exact ⟨I, (eqv I).mpr hi, hm, fun J hj => hbest J ((eqv J).mp hj)⟩
    · rintro ⟨I, hi, hm, hbest⟩
      exact ⟨I, (eqv I).mp hi, hm, fun J hj => hbest J ((eqv J).mpr hj)⟩
  · have hg : ¬ ((∀ e ∈ E, e.1 ≠ e.2) ∧ v ∈ V) := good
    simp only [gateInstance, if_neg hg]
    constructor
    · intro h
      exact (good ⟨h.1,h.2.1⟩).elim
    · intro h
      exact (List.not_mem_nil h.2.1).elim
