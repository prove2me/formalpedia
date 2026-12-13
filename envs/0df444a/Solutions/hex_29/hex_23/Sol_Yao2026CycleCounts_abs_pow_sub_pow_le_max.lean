-- Prove2me | solution 1 for Yao2026CycleCounts.abs_pow_sub_pow_le_max
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-13T15:17:42.08148+00:00
-- url     : https://prove2.me/submissions/a5c89a35-1730-47e7-978f-7ac70bd5dd9c

import Definitions.hex_d5.hex_2b.Def_Yao2026CycleCounts_Defs
import Mathlib
open Yao2026CycleCounts

open Finset Filter Topology

theorem solution (x y : ℝ) (k : ℕ) :
    |x ^ k - y ^ k| ≤ k * |x - y| * max |x| |y| ^ (k - 1) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  set M := max |x| |y|
  have hx : |x| ≤ M := le_max_left _ _
  have hy : |y| ≤ M := le_max_right _ _
  have key : x ^ k - y ^ k = (x - y) * ∑ i ∈ Finset.range k, x ^ i * y ^ (k - 1 - i) := by
    rw [mul_comm, ← Commute.geom_sum₂_mul (Commute.all x y)]
  rw [key, abs_mul]
  have hb : |∑ i ∈ Finset.range k, x ^ i * y ^ (k - 1 - i)| ≤ k * M ^ (k - 1) := by
    calc |∑ i ∈ Finset.range k, x ^ i * y ^ (k - 1 - i)|
        ≤ ∑ i ∈ Finset.range k, |x ^ i * y ^ (k - 1 - i)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i ∈ Finset.range k, M ^ (k - 1) := by
          apply Finset.sum_le_sum; intro i hi
          have hi' := Finset.mem_range.mp hi
          rw [abs_mul, abs_pow, abs_pow]
          calc |x| ^ i * |y| ^ (k - 1 - i) ≤ M ^ i * M ^ (k - 1 - i) :=
                mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) hx _) (pow_le_pow_left₀ (abs_nonneg _) hy _)
                  (by positivity) (by positivity)
            _ = M ^ (k - 1) := by rw [← pow_add]; congr 1; omega
      _ = k * M ^ (k - 1) := by simp
  calc |x - y| * |∑ i ∈ Finset.range k, x ^ i * y ^ (k - 1 - i)| ≤ |x - y| * (k * M ^ (k - 1)) :=
        mul_le_mul_of_nonneg_left hb (abs_nonneg _)
    _ = k * |x - y| * M ^ (k - 1) := by ring


