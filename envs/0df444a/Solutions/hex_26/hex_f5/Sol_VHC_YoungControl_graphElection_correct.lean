-- Prove2me | solution 1 for VHC.YoungControl.graphElection_correct
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-03T17:28:45.111832+00:00
-- url     : https://prove2.me/submissions/713b1e7f-e9eb-42f6-bdd6-df98ce1176b6

import Theorems.hex_04.hex_11.Thm_VHC_YoungControl_graphElection_two_contenders
import Theorems.hex_97.hex_90.Thm_VHC_YoungControl_graph_scores_iff_independent

open VHC VHC.YoungControl

private theorem attained {C : Finset ℕ} {B : List (List ℕ)} {c : ℕ}
    (hc : c ∈ C) : ∃ s, IsYoungScore C B c s := by
  classical
  let feasible := fun n : ℕ => ∃ W : List (List ℕ),
    W.Sublist B ∧ W.length = n ∧ WeakCondorcet C W c
  have hz : feasible 0 := ⟨[],List.nil_sublist _,rfl,hc,fun _ _ _ => le_rfl⟩
  refine ⟨Nat.findGreatest feasible B.length,Nat.findGreatest_spec (Nat.zero_le _) hz,?_⟩
  intro W hW hw
  exact Nat.le_findGreatest hW.length_le (show feasible W.length from ⟨W,hW,rfl,hw⟩)

private theorem compare (V U : List ℕ) (E : List (ℕ × ℕ)) (k v : ℕ) :
    let (C,R,A,b,p) := graphElection V U E k v
    b=k ∧ V.length+2 ≤ R.length ∧
    ∀ B : List (List ℕ), B.Sublist (R++A) → 2 ≤ B.length →
      (YoungWinner C.toFinset B p ↔ scoreTest C.toFinset B p) := by
  let tests := graphTests (V++U) E
  have mem (j : ℕ) (hj : j < 2) (n : ℕ) :
      j ∈ ((List.range (5+tests.length)).flatMap (cloneBlock n 0)).toFinset := by
    apply List.mem_toFinset.mpr
    exact List.mem_flatMap.mpr ⟨j,List.mem_range.mpr (by omega),by simp [cloneBlock,hj]⟩
  refine ⟨rfl,?_,?_⟩
  · simp [graphElection,cloneBallots] <;> omega
  · intro B hB hlen
    have hpC : 0 ∈ (graphElection V U E k v).1.toFinset := mem 0 (by decide) _
    have hqC : 1 ∈ (graphElection V U E k v).1.toFinset := mem 1 (by decide) _
    obtain ⟨sp,hp⟩ := @attained _ B 0 hpC
    obtain ⟨sq,hq⟩ := @attained _ B 1 hqC
    constructor
    · intro hw
      obtain ⟨h2,hqp⟩ := (graphElection_two_contenders V U E k v B hB hlen sp sq hp hq).mp hw
      exact ⟨sp,sq,hp,hq,h2,hqp⟩
    · rintro ⟨sp',sq',hp',hq',h2,hqp⟩
      exact (graphElection_two_contenders V U E k v B hB hlen sp' sq' hp' hq').mpr ⟨h2,hqp⟩

private theorem add_equiv (x : MemberAddInput) :
    CCAV true YoungWinner (graphAddElection x) ↔ CCAV true scoreTest (graphAddElection x) := by
  rcases x with ⟨V,U,E,k,v⟩
  by_cases hg : (∀ e ∈ E, e.1 ≠ e.2) ∧ v ∈ V
  · let old := V.eraseDups
    let pool := U.eraseDups.filter (fun u => !(old.contains u))
    have hi := compare old pool E k v
    simp only [graphAddElection,if_pos hg]
    change CCAV true YoungWinner (graphElection old pool E k v) ↔ CCAV true scoreTest (graphElection old pool E k v)
    generalize graphElection old pool E k v = a at hi ⊢
    rcases a with ⟨C,R,A,b,p⟩
    rcases hi with ⟨_,hlen,he⟩
    unfold CCAV
    apply and_congr_right; intro _
    apply and_congr_right; intro _
    apply exists_congr; intro W
    apply and_congr_right; intro hW
    apply and_congr_right; intro _
    exact he _ ((List.Sublist.refl R).append hW) (by simp; omega)
  · simp only [graphAddElection,if_neg hg]
    simp [CCAV]

private theorem del_equiv (x : GraphDelInput) :
    CCDV YoungWinner (graphDelElection x) ↔ CCDV scoreTest (graphDelElection x) := by
  rcases x with ⟨V,E,k,v⟩
  by_cases hg : (∀ e ∈ E, e.1 ≠ e.2) ∧ v ∈ V
  · let old := V.eraseDups
    have hi := compare old [] E (min k old.length) v
    simp only [graphDelElection,if_pos hg]
    change CCDV YoungWinner (let (C,R,_,b,p) := graphElection old [] E (min k old.length) v; (C,R,b,p)) ↔
      CCDV scoreTest (let (C,R,_,b,p) := graphElection old [] E (min k old.length) v; (C,R,b,p))
    generalize graphElection old [] E (min k old.length) v = a at hi ⊢
    rcases a with ⟨C,R,A,b,p⟩
    rcases hi with ⟨rfl,hlen,he⟩
    unfold CCDV
    apply and_congr_right; intro _
    apply and_congr_right; intro _
    apply exists_congr; intro W
    apply and_congr_right; intro hW
    apply and_congr_right; intro hk
    exact he W (hW.trans (List.sublist_append_left ..)) (by omega)
  · simp only [graphDelElection,if_neg hg]
    simp [CCDV]

theorem solution :
    (∀ x, ISMemberAdd x ↔ CCAV true YoungWinner (graphAddElection x)) ∧
    (∀ x, ISMemberDelete x ↔ CCDV YoungWinner (graphDelElection x)) := by
  exact ⟨fun x => (graph_scores_iff_independent.1 x).trans (add_equiv x).symm,
    fun x => (graph_scores_iff_independent.2 x).trans (del_equiv x).symm⟩
