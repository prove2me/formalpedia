-- Prove2me | solution 1 for ElliottHalberstam.window_le
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T13:09:42.119322+00:00
-- url     : https://prove2.me/submissions/08be1274-6eb6-4929-ab11-072706acb037

import Mathlib
import Definitions.hex_20.hex_86.Def_EH_LargeSieve

open Finset
open ElliottHalberstam
theorem solution (g : ℕ → ℝ) (hg : ∀ n, 0 ≤ g n) (H : ℕ) :
    H * ∑ t ∈ Ico H (2 * H), g t ≤ ∑ k ∈ range (2 * H), ∑ l ∈ range (2 * H), g (k + l) := by
  calc (H : ℝ) * ∑ t ∈ Ico H (2 * H), g t = ∑ _k ∈ range H, ∑ t ∈ Ico H (2 * H), g t := by
        rw [sum_const, card_range, nsmul_eq_mul]
    _ ≤ ∑ k ∈ range H, ∑ l ∈ range (2 * H), g (k + l) := by
        refine sum_le_sum fun k hk ↦ ?_
        rw [mem_range] at hk
        have e : ∑ t ∈ Ico H (2 * H), g t = ∑ l ∈ Ico (H - k) (2 * H - k), g (k + l) := by
          rw [sum_Ico_eq_sum_range, sum_Ico_eq_sum_range]
          have : 2 * H - k - (H - k) = 2 * H - H := by omega
          rw [this]
          refine sum_congr rfl fun i _ ↦ ?_
          congr 1; omega
        rw [e]
        refine sum_le_sum_of_subset_of_nonneg (fun l hl ↦ ?_) fun _ _ _ ↦ hg _
        rw [mem_Ico] at hl
        rw [mem_range]; omega
    _ ≤ ∑ k ∈ range (2 * H), ∑ l ∈ range (2 * H), g (k + l) :=
        sum_le_sum_of_subset_of_nonneg (range_mono (by omega))
          fun _ _ _ ↦ sum_nonneg fun _ _ ↦ hg _
