-- Prove2me | solution 1 for AgnosticTNS.Aux.FRS.fresh_partition
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T16:09:46.39151+00:00
-- url     : https://prove2.me/submissions/09ac7d8f-2b1e-40ef-8fe3-7b783f63e1fb

import Mathlib
import Definitions.hex_ea.hex_25.Def_AgnosticTNS_LearningSequence

namespace AgnosticTNS.Aux.FRSpf

variable {n : ℕ}

def desc (Ls : LearningSequence n) (k i : Fin Ls.L) : Prop :=
  Relation.ReflTransGen (fun a b : Fin Ls.L => a ∈ Ls.I b) k i

theorem desc_le (Ls : LearningSequence n) {k i : Fin Ls.L} (h : desc Ls k i) : k ≤ i := by
  induction h with
  | refl => exact le_rfl
  | tail _ hbc ih => exact le_trans ih (le_of_lt (Ls.I_lt _ _ hbc))

theorem desc_trans (Ls : LearningSequence n) {a b c : Fin Ls.L} (h1 : desc Ls a b)
    (h2 : desc Ls b c) : desc Ls a c := Relation.ReflTransGen.trans h1 h2

theorem mem_S_aux (Ls : LearningSequence n) : ∀ (m : ℕ) (i : Fin Ls.L), i.val = m →
    ∀ v, v ∈ Ls.S i ↔ ∃ k, desc Ls k i ∧ v ∈ Ls.F k := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro i hi v
    rw [Ls.S_eq i, Finset.mem_union, Finset.mem_biUnion]
    constructor
    · rintro (h | ⟨c, hc, hv⟩)
      · exact ⟨i, Relation.ReflTransGen.refl, h⟩
      · have hlt : c.val < m := hi ▸ Ls.I_lt i c hc
        obtain ⟨k, hk, hkv⟩ := (ih c.val hlt c rfl v).1 hv
        exact ⟨k, Relation.ReflTransGen.tail hk hc, hkv⟩
    · rintro ⟨k, hk, hkv⟩
      rcases (Relation.ReflTransGen.cases_tail_iff _ _ _).1 hk with h | ⟨c, hkc, hc⟩
      · subst h; exact Or.inl hkv
      · have hlt : c.val < m := hi ▸ Ls.I_lt i c hc
        exact Or.inr ⟨c, hc, (ih c.val hlt c rfl v).2 ⟨k, hkc, hkv⟩⟩

theorem mem_S (Ls : LearningSequence n) (i : Fin Ls.L) (v : Fin n) :
    v ∈ Ls.S i ↔ ∃ k, desc Ls k i ∧ v ∈ Ls.F k := mem_S_aux Ls i.val i rfl v

theorem not_root_of_mem (Ls : LearningSequence n) {k c : Fin Ls.L} (h : k ∈ Ls.I c) :
    k.val ≠ Ls.L - 1 := by
  intro hk
  apply Ls.root_no_parent c
  have : k = ⟨Ls.L - 1, by have := Ls.L_pos; omega⟩ := Fin.ext hk
  rw [← this]; exact h

theorem desc_chain (Ls : LearningSequence n) {k i : Fin Ls.L} (h : desc Ls k i) :
    ∀ j, desc Ls k j → desc Ls i j ∨ desc Ls j i := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => intro j hj; exact Or.inl hj
  | head h' hrest ih =>
    rename_i a c
    intro j hj
    rcases Relation.ReflTransGen.cases_head hj with h | ⟨c', hac', hc'j⟩
    · subst h
      exact Or.inr (Relation.ReflTransGen.head h' hrest)
    · have hu := Ls.parent_unique a (not_root_of_mem Ls h')
      have : c = c' := hu.unique h' hac'
      subst this
      exact ih j hc'j

theorem S_sub_of_desc (Ls : LearningSequence n) {i j : Fin Ls.L} (h : desc Ls i j) :
    Ls.S i ⊆ Ls.S j := by
  intro v hv
  obtain ⟨k, hk, hkv⟩ := (mem_S Ls i v).1 hv
  exact (mem_S Ls j v).2 ⟨k, desc_trans Ls hk h, hkv⟩

theorem nested_or_disjoint (Ls : LearningSequence n) (i j : Fin Ls.L) :
    Disjoint (Ls.S i) (Ls.S j) ∨ desc Ls i j ∨ desc Ls j i := by
  by_cases hd : Disjoint (Ls.S i) (Ls.S j)
  · exact Or.inl hd
  · right
    obtain ⟨v, hvi, hvj⟩ := Finset.not_disjoint_iff.1 hd
    obtain ⟨k, hk, hkv⟩ := (mem_S Ls i v).1 hvi
    obtain ⟨k', hk', hkv'⟩ := (mem_S Ls j v).1 hvj
    have hkk : k = k' := by
      by_contra hne
      exact Finset.disjoint_left.1 (Ls.F_disjoint k k' hne) hkv hkv'
    subst hkk
    exact desc_chain Ls hk j hk'

end AgnosticTNS.Aux.FRSpf

open AgnosticTNS AgnosticTNS.Aux.FRSpf in
theorem solution {n : ℕ} (Ls : LearningSequence n) :
    (∀ v : Fin n, ∃! i, v ∈ Ls.F i) ∧
      (Finset.univ.filter fun i => Ls.I i = ∅).card ≤ n := by
  classical
  refine ⟨fun v => ?_, ?_⟩
  · have hv : v ∈ Ls.S ⟨Ls.L - 1, by have := Ls.L_pos; omega⟩ := by rw [Ls.S_root]; simp
    obtain ⟨k, -, hk⟩ := (mem_S Ls _ v).1 hv
    refine ⟨k, hk, fun j hj => ?_⟩
    by_contra hne
    exact Finset.disjoint_left.1 (Ls.F_disjoint j k hne) hj hk
  · have hleaf : ∀ i ∈ Finset.univ.filter (fun i => Ls.I i = ∅), (Ls.F i).Nonempty := by
      intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      have := Ls.S_nonempty i
      rwa [Ls.S_eq i, hi, Finset.biUnion_empty, Finset.union_empty] at this
    calc (Finset.univ.filter fun i => Ls.I i = ∅).card
        ≤ ((Finset.univ.filter fun i => Ls.I i = ∅).biUnion Ls.F).card := by
          rw [Finset.card_biUnion (fun i _ j _ hij => Ls.F_disjoint i j hij)]
          rw [Finset.card_eq_sum_ones]
          exact Finset.sum_le_sum (fun i hi => (hleaf i hi).card_pos)
      _ ≤ n := (Finset.card_le_univ _).trans (by simp)
