-- Prove2me | solution 1 for GaussianSweep.lemma_8_3
-- status  : ACCEPTED   (prove)
-- author  : @Secousses
-- created : 2026-12-13T01:09:29.86184+00:00
-- url     : https://prove2.me/submissions/c01c05f5-e7d3-4069-a927-8f49460f9301

import Mathlib

open Finset

theorem w14_GaussianSweep_lemma_8_3_exists_v {Q P : Type} [Fintype Q] [DecidableEq Q] [Fintype P]
    (e : P → Finset Q) (he : ∀ p, (e p).card ≤ 2) (S : Finset Q) (hS : S.Nonempty) :
    ∃ v ∈ S, ((univ.filter fun p => e p ⊆ S).card : ℤ) - 1
          ≤ (univ.filter fun p => e p ⊆ S.erase v).card ∨
        (S.card : ℤ) - 2 ≤ (univ.filter fun p => e p ⊆ S.erase v).card := by
  by_contra hcon
  push Not at hcon
  set PS := univ.filter fun p => e p ⊆ S with hPS
  set d : Q → ℕ := fun v => (PS.filter fun p => v ∈ e p).card with hd
  have f1 : ∀ v ∈ S, (univ.filter fun p => e p ⊆ S.erase v).card + d v = PS.card := by
    intro v _
    have : (univ.filter fun p => e p ⊆ S.erase v) = PS.filter fun p => ¬ v ∈ e p := by
      ext p; simp [hPS, Finset.subset_erase]
    rw [this, hd, add_comm]
    exact Finset.card_filter_add_card_filter_not _
  have f2 : ∑ v ∈ S, d v ≤ 2 * PS.card := by
    simp only [hd, Finset.card_filter]
    rw [Finset.sum_comm]
    calc ∑ p ∈ PS, ∑ v ∈ S, (if v ∈ e p then 1 else 0) ≤ ∑ p ∈ PS, 2 := by
          apply Finset.sum_le_sum
          intro p _
          rw [← Finset.card_filter]
          exact (Finset.card_le_card (fun v hv => (Finset.mem_filter.1 hv).2)).trans (he p)
      _ = 2 * PS.card := by simp [mul_comm]
  have g1 : ∀ v ∈ S, 2 ≤ d v := by
    intro v hv
    have := (hcon v hv).1
    have := f1 v hv
    omega
  have g2 : ∀ v ∈ S, PS.card + 3 ≤ d v + S.card := by
    intro v hv
    have := (hcon v hv).2
    have := f1 v hv
    omega
  have s1 : ∑ v ∈ S, 2 ≤ ∑ v ∈ S, d v := Finset.sum_le_sum g1
  have s2 : ∑ v ∈ S, (PS.card + 3) ≤ ∑ v ∈ S, (d v + S.card) := Finset.sum_le_sum g2
  simp only [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul] at s1 s2
  obtain ⟨v, hv⟩ := hS
  have k3 := (hcon v hv).2
  have k3' : (3 : ℤ) ≤ S.card := by
    have : (0 : ℤ) ≤ (univ.filter fun p => e p ⊆ S.erase v).card := by positivity
    linarith
  have hck : (S.card : ℤ) ≤ PS.card := by
    have : S.card * 2 ≤ 2 * PS.card := s1.trans f2
    have : S.card ≤ PS.card := by omega
    exact_mod_cast this
  have s2' : (S.card : ℤ) * (PS.card + 3) ≤ 2 * PS.card + S.card * S.card := by
    have : S.card * (PS.card + 3) ≤ 2 * PS.card + S.card * S.card := by nlinarith
    exact_mod_cast this
  nlinarith [mul_nonneg (sub_nonneg.2 hck) (by linarith : (0 : ℤ) ≤ (S.card : ℤ) - 2)]

theorem w14_GaussianSweep_lemma_8_3_claim {Q P : Type} [Fintype Q] [DecidableEq Q] [Fintype P]
    (e : P → Finset Q) (he : ∀ p, (e p).card ≤ 2) :
    ∀ (n : ℕ) (S : Finset Q), S.card = n → ∃ l : List Q, l.Nodup ∧ l.toFinset = S ∧
      ∀ j, 1 ≤ j → j ≤ l.length →
        (j : ℤ) - ((univ.filter fun p => e p ⊆ (l.take j).toFinset).card : ℤ) ≤
          max 1 ((S.card : ℤ) - (univ.filter fun p => e p ⊆ S).card) := by
  intro n
  induction n with
  | zero =>
    intro S hS
    refine ⟨[], List.nodup_nil, ?_, ?_⟩
    · rw [Finset.card_eq_zero] at hS; simp [hS]
    · intro j h1 h2; simp at h2; omega
  | succ n ih =>
    intro S hS
    have hne : S.Nonempty := by rw [← Finset.card_pos]; omega
    obtain ⟨v, hv, hcond⟩ := w14_GaussianSweep_lemma_8_3_exists_v e he S hne
    have hcard : (S.erase v).card = n := by rw [Finset.card_erase_of_mem hv]; omega
    obtain ⟨l', nd, hl', hb⟩ := ih (S.erase v) hcard
    have hlen : l'.length = n := by rw [← List.toFinset_card_of_nodup nd, hl', hcard]
    have hvl : v ∉ l' := by
      intro h
      have : v ∈ l'.toFinset := List.mem_toFinset.2 h
      rw [hl'] at this; simp at this
    have hfin : (l' ++ [v]).toFinset = S := by
      rw [List.toFinset_append, hl']
      ext x; simp only [List.toFinset_cons, List.toFinset_nil, Finset.mem_union,
        Finset.mem_erase, Finset.mem_insert]
      constructor
      · rintro (h | h | h)
        · exact h.2
        · rw [h]; exact hv
        · simp at h
      · intro h
        by_cases hx : x = v
        · right; left; exact hx
        · left; exact ⟨hx, h⟩
    refine ⟨l' ++ [v], ?_, hfin, ?_⟩
    · rw [← List.concat_eq_append]; exact List.Nodup.concat hvl nd
    · intro j h1 h2
      rw [le_max_iff]
      by_cases hj : j ≤ l'.length
      · rw [List.take_append_of_le_length hj]
        have := hb j h1 hj
        rw [hcard] at this
        rcases le_max_iff.1 this with h | h
        · left; exact h
        · rcases hcond with hc | hc
          · right; rw [hS]; push_cast; linarith
          · left; rw [hS] at hc; push_cast at hc; linarith
      · have hjj : j = n + 1 := by simp at h2; omega
        right
        rw [List.take_of_length_le (by simp; omega), hfin, hS, hjj]

theorem solution {Q P : Type} [Fintype Q] [DecidableEq Q] [Fintype P] (e : P → Finset Q)
    (he : ∀ p, (e p).Nonempty ∧ (e p).card ≤ 2) :
    ∃ q : Fin (Fintype.card Q) ≃ Q, ∀ j : ℕ, j ≤ Fintype.card Q →
      (j : ℤ) - ((Finset.univ.filter fun p => ∀ x ∈ e p, (q.symm x : ℕ) < j).card : ℤ) ≤
        max 0 ((Fintype.card Q : ℤ) - Fintype.card P) + 1 := by
  obtain ⟨l, nd, hl, hb⟩ := w14_GaussianSweep_lemma_8_3_claim e (fun p => (he p).2)
    (Fintype.card Q) Finset.univ Finset.card_univ
  have hlen : Fintype.card Q = l.length := by
    rw [← List.toFinset_card_of_nodup nd, hl, Finset.card_univ]
  have hmem : ∀ x : Q, x ∈ l := fun x => List.mem_toFinset.1 (by rw [hl]; exact Finset.mem_univ x)
  refine ⟨(finCongr hlen).trans (nd.getEquivOfForallMemList l hmem), fun j hj => ?_⟩
  set q := (finCongr hlen).trans (nd.getEquivOfForallMemList l hmem) with hq
  have hall : (Finset.univ.filter fun p : P => e p ⊆ (Finset.univ : Finset Q)).card
      = Fintype.card P := by simp
  rcases Nat.eq_zero_or_pos j with h0 | h0
  · subst h0
    have : (0 : ℤ) ≤ ((Finset.univ.filter fun p => ∀ x ∈ e p, (q.symm x : ℕ) < 0).card : ℤ) := by
      positivity
    have := le_max_left (0 : ℤ) ((Fintype.card Q : ℤ) - Fintype.card P)
    push_cast; linarith
  · have key : ∀ x : Q, ((q.symm x : ℕ) < j) ↔ x ∈ l.take j := by
      intro x
      obtain ⟨i, rfl⟩ := q.surjective x
      rw [Equiv.symm_apply_apply]
      have hqi : q i = l[(i : ℕ)]'(by rw [← hlen]; exact i.2) := rfl
      rw [hqi, List.mem_take_iff_getElem]
      constructor
      · intro h
        exact ⟨i, by rw [lt_min_iff]; exact ⟨h, by rw [← hlen]; exact i.2⟩, rfl⟩
      · rintro ⟨i', hi', h⟩
        rw [lt_min_iff] at hi'
        rw [nd.getElem_inj_iff] at h
        omega
    have hset : (Finset.univ.filter fun p => ∀ x ∈ e p, (q.symm x : ℕ) < j)
        = (Finset.univ.filter fun p => e p ⊆ (l.take j).toFinset) := by
      ext p
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.subset_iff,
        List.mem_toFinset, key]
    rw [hset]
    have := hb j h0 (by rw [← hlen]; exact hj)
    rw [hall, Finset.card_univ] at this
    rcases le_max_iff.1 this with h | h
    · have := le_max_left (0 : ℤ) ((Fintype.card Q : ℤ) - Fintype.card P)
      linarith
    · have := le_max_right (0 : ℤ) ((Fintype.card Q : ℤ) - Fintype.card P)
      linarith
