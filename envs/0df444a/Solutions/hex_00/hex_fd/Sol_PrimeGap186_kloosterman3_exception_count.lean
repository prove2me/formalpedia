-- Prove2me | solution 1 for PrimeGap186.kloosterman3_exception_count
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-19T10:17:27.776708+00:00
-- url     : https://prove2.me/submissions/8aaab05a-5248-42f8-beb4-c36daee2fd45

import Mathlib
import Definitions.hex_96.hex_42.Def_PrimeGaps186Defs
import Theorems.hex_65.hex_09.Thm_PrimeGap186_kloosterman3_second_moment
namespace PrimeGap186
end PrimeGap186
open PrimeGap186
theorem solution (p : ℕ) [Fact p.Prime] (bad : Finset (ZMod p))
    (hbad : ∀ c ∈ bad, 3 < ‖normalizedKloosterman3 p c‖) :
    9 * bad.card < p - 1 := by
  have hp := (Fact.out : Nat.Prime p).two_le
  have hp0 : 0 < (p : ℝ) := by exact_mod_cast (Fact.out : Nat.Prime p).pos
  have he : ∑ c, ‖normalizedKloosterman3 p c‖ ^ 2 < (p : ℝ) - 1 := by
    apply lt_of_mul_lt_mul_left _ hp0.le
    rw [kloosterman3_second_moment]
    linarith
  have hr : 9 * (bad.card : ℝ) < (p : ℝ) - 1 := by
    calc
      _ = ∑ _c ∈ bad, (3 : ℝ)^2 := by rw [Finset.sum_const, nsmul_eq_mul]; ring
      _ ≤ ∑ c ∈ bad, ‖normalizedKloosterman3 p c‖^2 := by
        apply Finset.sum_le_sum
        intro c hc
        exact pow_le_pow_left₀ (by norm_num) (hbad c hc).le 2
      _ ≤ ∑ c : ZMod p, ‖normalizedKloosterman3 p c‖^2 :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => sq_nonneg _)
      _ < _ := he
  have hc : ((9 * bad.card : ℕ) : ℝ) < ((p - 1 : ℕ) : ℝ) := by
    rw [Nat.cast_sub (by omega : 1 ≤ p)]
    push_cast
    exact hr
  exact_mod_cast hc
