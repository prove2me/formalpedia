-- Prove2me | solution 1 for erdos349_floor_3_halves_even_reduction
-- status  : ACCEPTED   (prove)
-- author  : @1-13rm0d
-- created : 2026-12-19T04:17:44.895507+00:00
-- url     : https://prove2.me/submissions/5d3e41ff-e53b-4d1d-97f7-2fe3178fd8d5

import Mathlib

theorem solution
    (block : ∀ (x : ℝ) (k : ℕ), (∀ i : ℕ, i ≤ k + 2 → Odd ⌊x * (3 / 2 : ℝ) ^ i⌋) →
      (fun m : ℤ => 3 * m / 2)^[k] (⌊x / 2⌋ + 1) % 4 ≠ 1)
    (hits : ∀ N : ℕ, ∃ n > N, ∃ k : ℕ, (fun m : ℤ => 3 * m / 2)^[k] (3 ^ n / 2 ^ (n + 1) + 1) % 4 = 1) :
    {n : ℕ | Even ⌊(3 / 2 : ℝ) ^ n⌋}.Infinite := by
  intro finite
  obtain ⟨N, hN⟩ := finite.bddAbove
  obtain ⟨n, hn, k, hit⟩ := hits N
  have seed : ⌊(3 / 2 : ℝ) ^ n / 2⌋ = (3 : ℤ) ^ n / 2 ^ (n + 1) := by
    have h := Int.floor_div_cast_of_nonneg (show 0 ≤ (2 : ℤ) ^ (n + 1) by positivity)
      (((3 : ℤ) ^ n : ℤ) : ℝ)
    rw [Int.floor_intCast] at h
    push_cast at h
    rw [div_pow, div_div, ← pow_succ]
    exact h
  apply block ((3 / 2 : ℝ) ^ n) k _ (by rw [seed]; exact hit)
  intro i _
  rw [← pow_add, ← Int.not_even_iff_odd]
  intro he
  exact (not_le_of_gt (hn.trans_le (Nat.le_add_right n i))) (hN (a := n + i) he)
