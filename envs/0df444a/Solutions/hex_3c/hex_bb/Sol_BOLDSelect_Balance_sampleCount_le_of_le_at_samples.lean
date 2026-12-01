-- Prove2me | solution 1 for BOLDSelect.Balance.sampleCount_le_of_le_at_samples
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-30T23:25:46.857826+00:00
-- url     : https://prove2.me/submissions/5f7b290d-1fb6-41e9-8a6f-5c456743480d

import Mathlib
import Definitions.hex_d3.hex_5b.Def_BellWilliams2001_ThresholdPolicy_LargeDeviation
import Definitions.hex_fd.hex_38.Def_BOLDSelect_Balance_RateFunction
import Definitions.hex_20.hex_b5.Def_BOLDSelect_Balance_Algorithm
import Definitions.hex_11.hex_54.Def_BOLDSelect_Balance_Assumptions

open MeasureTheory Filter Topology Set
open scoped ENNReal
open BOLDSelect.Balance

theorem solution {M : ℕ} (xs : ℕ → Fin M) (x : Fin M) (g : ℕ → ℝ)
    (hg : Monotone g) (n1 : ℕ)
    (h : ∀ n ≥ n1, xs n = x → (sampleCount xs n x : ℝ) ≤ g n) :
    ∀ n ≥ n1, (sampleCount xs n x : ℝ) ≤ max (sampleCount xs n1 x : ℝ) (g n + 1) := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base => exact le_max_left _ _
  | succ n hn ih =>
    have hsucc : sampleCount xs (n + 1) x = sampleCount xs n x + if xs n = x then 1 else 0 := by
      unfold sampleCount
      rw [Finset.range_add_one, Finset.filter_insert]
      split_ifs with h
      · rw [Finset.card_insert_of_notMem (by simp)]
      · simp
    have hgm := hg (Nat.le_succ n)
    rw [hsucc]
    split_ifs with hx
    · push_cast
      have := h n hn hx
      exact le_max_of_le_right (by linarith)
    · simp only [add_zero]
      exact ih.trans (max_le_max le_rfl (by linarith))

