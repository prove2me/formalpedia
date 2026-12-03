-- Prove2me | solution 1 for almost_nav_claim1_half_small_ownership
-- status  : ACCEPTED   (prove)
-- author  : @avi
-- created : 2026-12-02T19:34:18.584538+00:00
-- url     : https://prove2.me/submissions/a25bbc0b-6bfd-418e-b9aa-3f5cc1b02d8e

import Mathlib
import Definitions.hex_18.hex_9c.Def_navigability

open Navigability

theorem solution {V : Type*} [Fintype V] [DecidableEq V]
    (d : V → V → ℝ) (S : Finset V) :
    S.card ≤ 2 * (S.filter fun v =>
      ((ownedBy d S v).card : ℝ) ≤ 2 * (Fintype.card V : ℝ) / S.card).card := by
  -- The ownership sets of distinct `v, w ∈ S` are disjoint.
  have hdisj : (S : Set V).PairwiseDisjoint (ownedBy d S) := by
    intro v hv w hw hvw
    rw [Function.onFun, Finset.disjoint_left]
    intro p hpv hpw
    simp only [ownedBy, Finset.mem_filter, Finset.mem_univ, true_and] at hpv hpw
    have h1 := hpv w hw (Ne.symm hvw)
    have h2 := hpw v hv hvw
    linarith
  have hsumle : ∑ v ∈ S, (ownedBy d S v).card ≤ Fintype.card V := by
    rw [← Finset.card_biUnion hdisj]
    exact Finset.card_le_univ _
  have hsplit := Finset.card_filter_add_card_filter_not (s := S)
    (fun v => ((ownedBy d S v).card : ℝ) ≤ 2 * (Fintype.card V : ℝ) / S.card)
  obtain ⟨B, hBdef⟩ : ∃ B, B = S.filter fun v =>
      ¬ (((ownedBy d S v).card : ℝ) ≤ 2 * (Fintype.card V : ℝ) / S.card) := ⟨_, rfl⟩
  rw [← hBdef] at hsplit
  by_cases hB : B.Nonempty
  · -- Markov: the "bad" points each own more than `2n/|S|`, but own at most `n` in total.
    have hBS : B ⊆ S := by rw [hBdef]; exact Finset.filter_subset _ _
    have hSpos : (0 : ℝ) < S.card := by
      exact_mod_cast Finset.card_pos.mpr (hB.mono hBS)
    have hlt : ∑ _v ∈ B, 2 * (Fintype.card V : ℝ) / S.card <
        ∑ v ∈ B, ((ownedBy d S v).card : ℝ) :=
      Finset.sum_lt_sum_of_nonempty hB fun v hv => by
        rw [hBdef, Finset.mem_filter, not_le] at hv
        exact hv.2
    have hle : ∑ v ∈ B, ((ownedBy d S v).card : ℝ) ≤ Fintype.card V := by
      have : ∑ v ∈ B, (ownedBy d S v).card ≤ ∑ v ∈ S, (ownedBy d S v).card :=
        Finset.sum_le_sum_of_subset hBS
      exact_mod_cast this.trans hsumle
    rw [Finset.sum_const, nsmul_eq_mul] at hlt
    have h1 : (B.card : ℝ) * (2 * (Fintype.card V : ℝ)) < Fintype.card V * S.card := by
      have := lt_of_lt_of_le hlt hle
      rwa [mul_div_assoc', div_lt_iff₀ hSpos] at this
    have hnR : (0 : ℝ) ≤ Fintype.card V := Nat.cast_nonneg _
    have key : 2 * (B.card : ℝ) < S.card := by
      by_contra hc
      push Not at hc
      nlinarith [mul_nonneg hnR (by linarith : (0 : ℝ) ≤ 2 * B.card - S.card)]
    have : 2 * B.card < S.card := by exact_mod_cast key
    omega
  · rw [Finset.not_nonempty_iff_eq_empty] at hB
    rw [hB, Finset.card_empty] at hsplit
    omega
