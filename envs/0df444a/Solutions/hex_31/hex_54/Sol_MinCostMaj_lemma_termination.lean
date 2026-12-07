-- Prove2me | solution 1 for MinCostMaj.lemma_termination
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-07T21:49:06.880186+00:00
-- url     : https://prove2.me/submissions/0ff23dee-7129-4227-9e7c-c6dfdb8f92e6

import Mathlib
import Definitions.hex_b8.hex_da.Def_MinCostMaj_Levels

namespace CCMCM
open MinCostMaj

variable {D : Type*} [DecidableEq D]

open Classical in
/-- potential: number of values with marginal below the current threshold -/
noncomputable def pot (S : Finset D) (lam : D → ℝ) (t : ℕ → ℝ) (L : ℕ) : ℕ :=
  (S.filter fun b => lam b < t L).card

theorem good_iff (S : Finset D) (lam : D → ℝ) (t : ℕ → ℝ) (L : ℕ) :
    IsGood S lam t L ↔ ¬ (witnesses S lam t L).Nonempty := by
  classical
  unfold IsGood witnesses
  constructor
  · rintro h ⟨a, ha⟩
    rw [Finset.mem_filter] at ha
    exact h ⟨a, ha.1, ha.2⟩
  · rintro h ⟨a, ha, hb⟩
    exact h ⟨a, Finset.mem_filter.2 ⟨ha, hb⟩⟩

theorem ell_spec (x : ℝ) (hx : 0 < x) : ((1 : ℝ) / 2) ^ ell x < x := by
  have hne : {i : ℕ | ((1 : ℝ) / 2) ^ i < x}.Nonempty :=
    exists_pow_lt_of_lt_one hx (by norm_num)
  exact Nat.sInf_mem hne

theorem pot_step (S : Finset D) (lam : D → ℝ) (hlam : IsProbVec S lam) (t : ℕ → ℝ)
    (ht : ∀ i, 1 ≤ i → ((1 : ℝ) / 2) ^ i ≤ t i ∧ t i ≤ 2 * ((1 : ℝ) / 2) ^ i) (L : ℕ)
    (h : (witnesses S lam t L).Nonempty) :
    pot S lam t (step S lam t L) < pot S lam t L := by
  classical
  obtain ⟨a, ha, hmin⟩ := Finset.exists_mem_eq_inf' h lam
  have ha' := ha
  unfold witnesses at ha'
  rw [Finset.mem_filter] at ha'
  obtain ⟨haS, halt, j, -, -, B, -, haB, hB1, hB2⟩ := ha'
  have hpos : 0 < lam a := by
    unfold lamSet at hB1 hB2
    rw [Finset.sum_insert haB] at hB2
    linarith
  have hstep : step S lam t L = ell (lam a) + 1 := by
    unfold step; rw [dif_pos h, hmin]
  have hlt : t (step S lam t L) < lam a := by
    rw [hstep]
    have h1 := (ht (ell (lam a) + 1) (by omega)).2
    have h2 := ell_spec (lam a) hpos
    rw [pow_succ] at h1
    linarith
  unfold pot
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_of_subset]
  · exact ⟨a, Finset.mem_filter.2 ⟨haS, halt⟩, fun hc => by
      have := (Finset.mem_filter.1 hc).2; linarith⟩
  · intro b hb
    rw [Finset.mem_filter] at hb ⊢
    exact ⟨hb.1, by linarith [hb.2]⟩

theorem main (S : Finset D) (lam : D → ℝ) (hlam : IsProbVec S lam) (t : ℕ → ℝ)
    (ht : ∀ i, 1 ≤ i → ((1 : ℝ) / 2) ^ i ≤ t i ∧ t i ≤ 2 * ((1 : ℝ) / 2) ^ i) :
    ∀ (n L : ℕ), pot S lam t L ≤ n → ∃ k ≤ n, IsGood S lam t ((step S lam t)^[k] L) := by
  classical
  intro n
  induction n with
  | zero =>
    intro L hL
    refine ⟨0, le_rfl, ?_⟩
    rw [Function.iterate_zero, id, good_iff]
    rintro ⟨a, ha⟩
    unfold witnesses at ha
    rw [Finset.mem_filter] at ha
    have : a ∈ S.filter fun b => lam b < t L := Finset.mem_filter.2 ⟨ha.1, ha.2.1⟩
    unfold pot at hL
    have := Finset.card_pos.2 ⟨a, this⟩
    omega
  | succ n ih =>
    intro L hL
    by_cases hg : IsGood S lam t L
    · exact ⟨0, Nat.zero_le _, by simpa using hg⟩
    · rw [good_iff, not_not] at hg
      have := pot_step S lam hlam t ht L hg
      obtain ⟨k, hk, hgood⟩ := ih (step S lam t L) (by omega)
      exact ⟨k + 1, by omega, by rw [Function.iterate_succ_apply]; exact hgood⟩

end CCMCM

open MinCostMaj in
theorem solution {D : Type*} [DecidableEq D] (S : Finset D) (lam : D → ℝ)
    (hlam : IsProbVec S lam) (t : ℕ → ℝ)
    (ht : ∀ i, 1 ≤ i → ((1 : ℝ) / 2) ^ i ≤ t i ∧ t i ≤ 2 * ((1 : ℝ) / 2) ^ i) :
    ∃ n ≤ S.card, IsGood S lam t ((step S lam t)^[n] 1) := by
  classical
  exact CCMCM.main S lam hlam t ht S.card 1 (Finset.card_filter_le _ _)
