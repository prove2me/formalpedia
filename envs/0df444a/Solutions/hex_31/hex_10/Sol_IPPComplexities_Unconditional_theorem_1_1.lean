-- Prove2me | solution 1 for IPPComplexities.Unconditional.theorem_1_1
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T18:38:12.468458+00:00
-- url     : https://prove2.me/submissions/2a74f519-dc09-40bc-9b91-0cc0ee677fb8

import Theorems.hex_71.hex_40.Thm_IPPComplexities_Unconditional_Diag_machine
import Theorems.hex_08.hex_f4.Thm_IPPComplexities_Unconditional_Diag_lower_bound

open IPPComplexities.Unconditional

theorem solution :
    ∃ (L : Property) (ε₀ : ℝ) (M : Decider) (C : ℕ),
      0 < ε₀ ∧ ε₀ < 1 ∧ 0 < C ∧
      DecidesWithin M L (fun n => 2 ^ (2 ^ (C * (n + 1)))) ∧
      ∀ (V : System) (q c : ℕ → ℕ),
        ValidAt L ε₀ V → ResourceBounds V q c →
        ∃ (κ : ℝ) (N : ℕ), 0 < κ ∧ 2 ≤ N ∧
          ∀ n : ℕ, N ≤ n →
            κ * ((n : ℝ) / Real.logb 2 (n : ℝ)) ≤ (q n + c n : ℕ) := by
  obtain ⟨M, C, hC, hM⟩ := Diag.machine
  exact ⟨Diag.LH, 1 / 16, M, C, by norm_num, by norm_num, hC, hM, Diag.lower_bound⟩
