-- Prove2me | solution 1 for GivenDegreeSeq.GraphLimit.slackE_min_initial_segment
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-04T11:58:13.561645+00:00
-- url     : https://prove2.me/submissions/f1f1fc7f-0a39-47bd-91b6-cb18f245e4d9

import Mathlib
import Definitions.hex_7a.hex_4b.Def_GivenDegreeSeq_GraphLimit_Phi

open GivenDegreeSeq.GraphLimit

theorem solution (n : ℕ) (d : Fin n → ℝ) (hd : Antitone d)
    (B : Finset (Fin n)) :
    slackE d (Finset.univ.filter (fun i : Fin n => (i : ℕ) < B.card)) ≤ slackE d B := by
  set k := B.card with hk
  set S : Finset (Fin n) := Finset.univ.filter (fun i : Fin n => (i : ℕ) < k) with hS
  have hkn : k ≤ n := by
    simpa using Finset.card_le_univ B
  have hSc : S.card = k := by
    rw [hS, Fin.card_filter_val_lt]; omega
  set g : Fin n → ℝ := fun j => min (d j) (k : ℝ) + d j with hg
  -- E(A) = Σ_univ min(d,k) + k(k-1) - Σ_A g for |A| = k
  have key : ∀ A : Finset (Fin n), A.card = k →
      slackE d A = (∑ j, min (d j) (k : ℝ)) + (k : ℝ) * ((k : ℝ) - 1) - ∑ j ∈ A, g j := by
    intro A hA
    unfold slackE
    rw [hA, ← Finset.sum_compl_add_sum A (fun j => min (d j) (k : ℝ))]
    simp only [hg, Finset.sum_add_distrib]
    ring
  have hganti : Antitone g := by
    intro a b hab
    simp only [hg]
    have := hd hab
    have := min_le_min_right (k : ℝ) this
    linarith
  -- elements of S \ B are below every element of B \ S
  have hlt : ∀ s ∈ S \ B, ∀ b ∈ B \ S, g b ≤ g s := by
    intro s hs b hb
    simp only [Finset.mem_sdiff, hS, Finset.mem_filter, Finset.mem_univ, true_and] at hs hb
    apply hganti
    rw [Fin.le_def]; omega
  have hcard : (B \ S).card = (S \ B).card := by
    have h1 := Finset.card_sdiff_add_card_inter B S
    have h2 := Finset.card_sdiff_add_card_inter S B
    rw [Finset.inter_comm] at h2
    omega
  have hsum : ∑ j ∈ B \ S, g j ≤ ∑ j ∈ S \ B, g j := by
    set m := (S \ B).card
    have h : (m : ℝ) * ∑ j ∈ B \ S, g j ≤ (m : ℝ) * ∑ j ∈ S \ B, g j := by
      calc (m : ℝ) * ∑ j ∈ B \ S, g j = ∑ b ∈ B \ S, ∑ s ∈ S \ B, g b := by
            rw [Finset.mul_sum]; simp [m]
        _ ≤ ∑ b ∈ B \ S, ∑ s ∈ S \ B, g s := by
            apply Finset.sum_le_sum; intro b hb
            apply Finset.sum_le_sum; intro s hs
            exact hlt s hs b hb
        _ = (m : ℝ) * ∑ j ∈ S \ B, g j := by
            rw [Finset.sum_comm, Finset.mul_sum]; simp [m, hcard]
    rcases Nat.eq_zero_or_pos m with hm | hm
    · have e1 : S \ B = ∅ := Finset.card_eq_zero.mp hm
      have e2 : B \ S = ∅ := Finset.card_eq_zero.mp (hcard.trans hm)
      simp [e1, e2]
    · exact le_of_mul_le_mul_left h (by exact_mod_cast hm)
  have hB : ∑ j ∈ B, g j ≤ ∑ j ∈ S, g j := by
    rw [← Finset.sum_inter_add_sum_sdiff B S g, ← Finset.sum_inter_add_sum_sdiff S B g,
      Finset.inter_comm]
    linarith
  rw [key S hSc, key B rfl]
  linarith
