-- Prove2me | solution 1 for ChoresWMMS.slot_layout
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T05:52:41.165255+00:00
-- url     : https://prove2.me/submissions/2adfc106-9c40-4518-9b04-8d3e4a425ac3

import Mathlib

open Finset

theorem solution (S : ℝ) (hS : 0 ≤ S) :
    ∑ s ∈ range ⌈S⌉₊, min (max (S - s) 0) 1 = S ∧
    (∀ s : ℕ, s + 1 < ⌈S⌉₊ → min (max (S - s) 0) 1 = 1) ∧
    (∀ s : ℕ, s < ⌈S⌉₊ → 0 < min (max (S - s) 0) 1) := by
  set q := ⌈S⌉₊ with hq
  have hq1 : S ≤ q := Nat.le_ceil S
  have hq2 : ∀ s : ℕ, s < q → (s : ℝ) < S := by
    intro s hs
    have := Nat.lt_ceil.mp hs
    exact this
  have hfull : ∀ s : ℕ, s + 1 < q → min (max (S - s) 0) 1 = 1 := by
    intro s hs
    have : ((s + 1 : ℕ) : ℝ) < S := hq2 (s + 1) hs
    push_cast at this
    rw [max_eq_left (by linarith), min_eq_right (by linarith)]
  refine ⟨?_, hfull, ?_⟩
  · rcases Nat.eq_zero_or_pos q with h0 | hpos
    · rw [h0, Finset.sum_range_zero]
      have : S ≤ 0 := by rw [h0] at hq1; simpa using hq1
      linarith
    · obtain ⟨k, hk⟩ : ∃ k, q = k + 1 := ⟨q - 1, by omega⟩
      rw [hk, Finset.sum_range_succ]
      have hsum : ∑ s ∈ range k, min (max (S - s) 0) 1 = k := by
        rw [Finset.sum_congr rfl (fun s hs => hfull s (by rw [Finset.mem_range] at hs; omega))]
        simp
      rw [hsum]
      have hk1 : (k : ℝ) < S := hq2 k (by omega)
      have hk2 : S ≤ k + 1 := by rw [hk] at hq1; push_cast at hq1; exact hq1
      rw [max_eq_left (by linarith), min_eq_left (by linarith)]
      ring
  · intro s hs
    have := hq2 s hs
    rw [max_eq_left (by linarith)]
    exact lt_min (by linarith) one_pos
