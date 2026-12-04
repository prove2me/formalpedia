-- Prove2me | solution 1 for TwinWidthI.FOInterp.lemma_5_2_graph
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-03T12:36:25.247153+00:00
-- url     : https://prove2.me/submissions/052238ef-fd99-4faa-a1c4-a3511f0e633d

import Definitions.hex_16.hex_68.Def_TwinWidthI_FOInterp_Setting
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset

open Finset TwinWidthI.BoolWidth TwinWidthI.FOInterp

namespace RefinesProof

variable {V : Type*} [Fintype V] [DecidableEq V]
private abbrev Part (V : Type*) [Fintype V] [DecidableEq V] := Finpartition (univ : Finset V)

private def Good (G : SimpleGraph V) (t : ℕ) (Q : Part V) : Prop :=
  ∃ (N : ℕ) (P : Fin (N+1) → Part V), P 0 = Q ∧ (P (Fin.last N)).parts.card ≤ 1 ∧
    (∀ i : Fin N, IsMergeStep (P i.castSucc) (P i.succ)) ∧ ∀ i, IsDPartition G (P i) t

private lemma good_end {G : SimpleGraph V} {t : ℕ} {P : Part V} (hc : P.parts.card ≤ 1) :
    Good G t P := by
  classical
  refine ⟨0, fun _ => P, rfl, hc, Fin.elim0, fun _ X hX => ?_⟩
  have e : P.parts.filter (fun Y => Y ≠ X ∧ ¬ Homogeneous G X Y) = ∅ := by
    apply eq_empty_iff_forall_notMem.2
    intro Y hY
    obtain ⟨hm, hne, _⟩ := mem_filter.1 hY
    exact hne (card_le_one.1 hc Y hm X hX)
  simp [e]

private lemma good_step {G : SimpleGraph V} {t : ℕ} {P Q : Part V} (hm : IsMergeStep P Q)
    (hd : IsDPartition G P t) (hq : Good G t Q) : Good G t P := by
  obtain ⟨N,F,h0,hl,hs,hw⟩ := hq
  refine ⟨N+1, Fin.cons P F, rfl, ?_, ?_, ?_⟩
  · exact hl
  · intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · simpa [h0] using hm
    · rw [Fin.castSucc_succ]
      exact hs j
  · exact Fin.cases hd hw

private lemma intermediate_width {G : SimpleGraph V} {F P C : Part V} {r h : ℕ}
    (hf : RRefines r F C) (hFP : F ≤ P) (hPC : P ≤ C) (hd : IsDPartition G C h) :
    IsDPartition G P (r * (h + 1)) := by
  classical
  let inside (A : Finset V) := P.parts.filter (· ⊆ A)
  have cap (A : Finset V) (hA : A ∈ C.parts) : #(inside A) ≤ r := by
    have contained (B : Finset V) (hB : B ∈ P.parts) := Finpartition.exists_le_of_le hFP hB
    choose f hfmem hfsub using contained
    rw [← card_attach]
    apply le_trans (card_le_card_of_injOn (fun B : ↥(inside A) => f B.1 (mem_filter.1 B.2).1) ?_ ?_) (hf.2 A hA)
    · intro B _
      exact mem_filter.2 ⟨hfmem _ _, (hfsub _ _).trans (mem_filter.1 B.2).2⟩
    · intro B _ D _ heq
      obtain ⟨v,hv⟩ := F.nonempty_of_mem_parts (hfmem B.1 (mem_filter.1 B.2).1)
      change f B.1 _ = f D.1 _ at heq
      exact Subtype.ext (P.eq_of_mem_parts (mem_filter.1 B.2).1 (mem_filter.1 D.2).1
        (hfsub _ _ hv) (hfsub _ _ (heq ▸ hv)))
  intro X hX
  obtain ⟨A,hA,hXA⟩ := hPC hX
  let bad := C.parts.filter (fun B => B ≠ A ∧ ¬ Homogeneous G A B)
  let candidates := insert A bad
  have count : #candidates ≤ h + 1 := (card_insert_le _ _).trans (Nat.add_le_add_right (hd A hA) 1)
  apply le_trans (card_le_card (t := candidates.biUnion inside) ?_)
  · calc
      #(candidates.biUnion inside) ≤ ∑ B ∈ candidates, #(inside B) := card_biUnion_le
      _ ≤ ∑ _B ∈ candidates, r := by
        apply sum_le_sum
        intro B hB
        rcases mem_insert.1 hB with rfl | hbad
        · exact cap _ hA
        · exact cap _ (mem_filter.1 hbad).1
      _ = #candidates * r := by simp
      _ ≤ r * (h + 1) := by rw [Nat.mul_comm]; exact Nat.mul_le_mul_left _ count
  · intro Y hY
    obtain ⟨hm, _, hred⟩ := mem_filter.1 hY
    obtain ⟨B,hB,hYB⟩ := hPC hm
    refine mem_biUnion.2 ⟨B, ?_, mem_filter.2 ⟨hm,hYB⟩⟩
    apply mem_insert.2
    by_cases e : B = A
    · exact Or.inl e
    · refine Or.inr (mem_filter.2 ⟨hB,e,?_⟩)
      rintro (hall | hnone)
      · exact hred (Or.inl fun x hx y hy => hall x (hXA hx) y (hYB hy))
      · exact hred (Or.inr fun x hx y hy => hnone x (hXA hx) y (hYB hy))

private lemma merge_pair {P C : Part V} (hPC : P ≤ C) (hne : P ≠ C) :
    ∃ A ∈ C.parts, ∃ X ∈ P.parts, ∃ Y ∈ P.parts, X ≠ Y ∧ X ⊆ A ∧ Y ⊆ A := by
  classical
  by_contra h
  apply hne (le_antisymm hPC ?_)
  intro A hA
  obtain ⟨X,hX,hXA⟩ := Finpartition.exists_le_of_le hPC hA
  refine ⟨X,hX,?_⟩
  intro v hv
  obtain ⟨Y,hY,hvY⟩ := P.exists_mem (mem_univ v)
  obtain ⟨B,hB,hYB⟩ := hPC hY
  obtain rfl := C.eq_of_mem_parts hB hA (hYB hvY) hv
  by_cases he : X = Y
  · exact he ▸ hvY
  · exact False.elim (h ⟨B,hA,X,hX,Y,hY,he,hXA,hYB⟩)

private lemma merge_next {P C : Part V} (hPC : P ≤ C) (hne : P ≠ C) :
    ∃ M : Part V, IsMergeStep P M ∧ P ≤ M ∧ M ≤ C ∧ #M.parts < #P.parts := by
  classical
  obtain ⟨A,hA,X,hX,Y,hY,hne,hXA,hYA⟩ := merge_pair hPC hne
  let rest := (P.parts.erase X).erase Y
  let parts := insert (X ∪ Y) rest
  have keep {Z : Finset V} : Z ∈ rest ↔ Z ≠ Y ∧ Z ≠ X ∧ Z ∈ P.parts := by
    simp only [rest, mem_erase]
  have below (Z : Finset V) (hZ : Z ∈ P.parts) : ∃ W ∈ parts, Z ⊆ W := by
    by_cases ex : Z = X
    · exact ⟨_,mem_insert_self _ _,ex ▸ subset_union_left⟩
    by_cases ey : Z = Y
    · exact ⟨_,mem_insert_self _ _,ey ▸ subset_union_right⟩
    exact ⟨Z,mem_insert_of_mem (keep.2 ⟨ey,ex,hZ⟩),Subset.rfl⟩
  have apart (Z : Finset V) (hZ : Z ∈ rest) : Disjoint (X ∪ Y) Z := by
    obtain ⟨hzy,hzx,hZ⟩ := keep.1 hZ
    exact disjoint_sup_left.2 ⟨P.disjoint hX hZ (Ne.symm hzx),P.disjoint hY hZ (Ne.symm hzy)⟩
  let M : Part V := {
    parts := parts
    supIndep := by
      apply supIndep_iff_pairwiseDisjoint.2
      intro U hU W hW hUW
      rcases mem_insert.1 hU with rfl | hU <;> rcases mem_insert.1 hW with rfl | hW
      · exact (hUW rfl).elim
      · exact apart W hW
      · exact (apart U hU).symm
      · exact P.disjoint (keep.1 hU).2.2 (keep.1 hW).2.2 hUW
    sup_parts := by
      apply eq_univ_of_forall
      intro v
      obtain ⟨Z,hZ,hv⟩ := P.exists_mem (mem_univ v)
      obtain ⟨W,hW,hZW⟩ := below Z hZ
      exact mem_sup.2 ⟨W,hW,hZW hv⟩
    bot_notMem := by
      intro he
      rcases mem_insert.1 he with e | h
      · exact P.ne_empty hX (eq_empty_iff_forall_notMem.2 fun v hv => by
          have hm : v ∈ X ∪ Y := mem_union_left _ hv
          rw [← e] at hm
          exact notMem_empty _ hm)
      · exact P.bot_notMem (keep.1 h).2.2 }
  refine ⟨M, ⟨X,hX,Y,hY,hne,rfl⟩, (fun {_} h => below _ h), ?_, ?_⟩
  · intro W hW
    rcases mem_insert.1 hW with rfl | hW
    · exact ⟨A,hA,union_subset hXA hYA⟩
    · exact hPC (keep.1 hW).2.2
  · have hy := card_erase_add_one (mem_erase.2 ⟨Ne.symm hne,hY⟩)
    have hx := card_erase_add_one hX
    exact lt_of_le_of_lt (card_insert_le _ _) (by dsimp [rest] at *; omega)

private lemma bridge {G : SimpleGraph V} {F C : Part V} {r h : ℕ}
    (hf : RRefines r F C) (hd : IsDPartition G C h) (hc : Good G (r * (h+1)) C)
    (P : Part V) (hFP : F ≤ P) (hPC : P ≤ C) : Good G (r * (h+1)) P := by
  by_cases e : P = C
  · exact e ▸ hc
  · obtain ⟨M,hm,hPM,hMC,hlt⟩ := merge_next hPC e
    exact good_step hm (intermediate_width hf hFP hPC hd) (bridge hf hd hc M (hFP.trans hPM) hMC)
termination_by #P.parts

end RefinesProof

section

theorem solution {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (r h s : ℕ) (Q : Fin (s + 1) → Finpartition (univ : Finset V)) (h0 : Q 0 = ⊥)
    (hlast : #(Q (Fin.last s)).parts ≤ 1)
    (href : ∀ i : Fin s, RRefines r (Q i.castSucc) (Q i.succ))
    (hd : ∀ i, TwinWidthI.BoolWidth.IsDPartition G (Q i) h) :
    TwinWidthI.BoolWidth.TwinWidthLE G (r * (h + 1)) := by
  have suffix (i : Fin (s+1)) : RefinesProof.Good G (r * (h+1)) (Q i) := by
    refine Fin.reverseInduction (RefinesProof.good_end hlast) ?_ i
    intro j ih
    exact RefinesProof.bridge (href j) (hd j.succ) ih _ le_rfl (href j).1
  have start := suffix 0
  rw [h0] at start
  exact start
