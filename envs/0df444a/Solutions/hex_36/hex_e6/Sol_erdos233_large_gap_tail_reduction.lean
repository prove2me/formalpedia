-- Prove2me | solution 1 for erdos233_large_gap_tail_reduction
-- status  : ACCEPTED   (prove)
-- author  : @1-13rm0d
-- created : 2026-12-19T04:19:00.518221+00:00
-- url     : https://prove2.me/submissions/712be9d2-09ec-4345-87fa-3b678c39b3d7

import Mathlib

open Filter Asymptotics
open scoped Classical

theorem solution
    (h1 : (∃ B : ℝ, 0 < B ∧ ∀ k : ℕ, 1 ≤ k →
      ((∑ n ∈ Finset.Ico (2 ^ k) (2 ^ (k + 1)), ((n + 1).nth Nat.Prime - n.nth Nat.Prime) : ℕ) : ℝ) ≤
        B * (2 ^ k : ℝ) * (k : ℝ)) →
      (∃ A C : ℝ, 0 < A ∧ 0 < C ∧ ∀ k : ℕ, 1 ≤ k →
        ((∑ n ∈ (Finset.Ico (2 ^ k) (2 ^ (k + 1))).filter
            (fun n => A * (k : ℝ) < (((n + 1).nth Nat.Prime - n.nth Nat.Prime : ℕ) : ℝ)),
            ((n + 1).nth Nat.Prime - n.nth Nat.Prime) ^ 2 : ℕ) : ℝ) ≤
          C * (2 ^ k : ℝ) * (k : ℝ) ^ 2) →
      (fun N : ℕ => ((∑ n ∈ Finset.range N, ((n + 1).nth Nat.Prime - n.nth Nat.Prime) ^ 2 : ℕ) : ℝ)) =O[atTop]
        (fun N : ℕ => (N : ℝ) * (Real.log (N : ℝ)) ^ 2))
    (h2 : ∃ B : ℝ, 0 < B ∧ ∀ k : ℕ, 1 ≤ k →
      ((∑ n ∈ Finset.Ico (2 ^ k) (2 ^ (k + 1)), ((n + 1).nth Nat.Prime - n.nth Nat.Prime) : ℕ) : ℝ) ≤
        B * (2 ^ k : ℝ) * (k : ℝ))
    (h3 : ∃ A C : ℝ, 0 < A ∧ 0 < C ∧ ∀ k : ℕ, 1 ≤ k →
      ((∑ n ∈ (Finset.Ico (2 ^ k) (2 ^ (k + 1))).filter
          (fun n => A * (k : ℝ) < (((n + 1).nth Nat.Prime - n.nth Nat.Prime : ℕ) : ℝ)),
          ((n + 1).nth Nat.Prime - n.nth Nat.Prime) ^ 2 : ℕ) : ℝ) ≤
        C * (2 ^ k : ℝ) * (k : ℝ) ^ 2) :
    (fun N => ((∑ n ∈ Finset.range N, ((n + 1).nth Nat.Prime - n.nth Nat.Prime) ^ 2) : ℝ)) =O[atTop]
      fun N => N * (Real.log N) ^ 2 := by
  have h := h1 h2 h3
  have hsub : ∀ n : ℕ, (((n + 1).nth Nat.Prime - n.nth Nat.Prime : ℕ) : ℝ) =
      ((n + 1).nth Nat.Prime : ℝ) - (n.nth Nat.Prime : ℝ) := fun n =>
    Nat.cast_sub (Nat.nth_strictMono Nat.infinite_setOf_prime (Nat.lt_succ_self n)).le
  simpa [Nat.cast_sum, Nat.cast_pow, hsub] using h
