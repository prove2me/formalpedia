-- Prove2me | solution 2 for StabilizerExtentGeometry.dicke_bipartite_k33_max
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T01:06:38.026939+00:00
-- url     : https://prove2.me/submissions/7b7bdf7c-9590-41a7-ba9b-f1bb3d01773c

import Mathlib.Tactic

theorem solution :
    ∀ s a b : Nat, 1 ≤ a → 1 ≤ b → a + b = s →
      16 * (a * b) * (a * b) ≤ 81 * 2 ^ (s - 2) := by
  intro s a b ha hb hs
  have key : ∀ k : ℕ, (k + 2) ^ 4 ≤ 81 * 2 ^ k := by
    intro k
    induction k with
    | zero => norm_num
    | succ n ih =>
      by_cases h : n < 5
      · interval_cases n <;> norm_num
      · rw [pow_succ]
        have h5 : 5 ≤ n := by omega
        have step : (n + 1 + 2) ^ 4 ≤ 2 * (n + 2) ^ 4 := by
          obtain ⟨m, rfl⟩ : ∃ m, n = m + 5 := ⟨n - 5, by omega⟩
          ring_nf
          nlinarith [Nat.zero_le (m*m*m), Nat.zero_le (m*m), Nat.zero_le m]
        have e4 : (n + 1 + 2) ^ 4 = (n + 1 + 2) ^ 3 * (n + 1 + 2) := by ring
        omega
  have h1 : 4 * (a * b) ≤ s * s := by subst hs; nlinarith [sq_nonneg ((a:ℤ) - b)]
  have h2 : 16 * (a * b) * (a * b) ≤ s ^ 4 := by
    have := Nat.mul_le_mul h1 h1
    nlinarith [this]
  obtain ⟨k, hk⟩ : ∃ k, s = k + 2 := ⟨s - 2, by omega⟩
  have := key k
  rw [hk] at h2 ⊢
  simpa using h2.trans this
