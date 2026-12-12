-- Prove2me | solution 1 for StabilizerExtentGeometry.dual_d2_triple_witness_bound
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T01:01:18.979607+00:00
-- url     : https://prove2.me/submissions/8b857f70-0d35-4477-b296-06d2ddb3625c

import Mathlib.Tactic

theorem solution :
    ∀ m : Nat, 1 ≤ m → 4 * (m * m) ≤ 9 * 2 ^ (m - 1) := by
  intro m hm
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  have key : ∀ k : ℕ, 4 * ((k + 1) * (k + 1)) ≤ 9 * 2 ^ k := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      by_cases h : k < 6
      · interval_cases k <;> norm_num
      · obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
        have := ih j (by omega)
        rw [pow_succ]
        nlinarith [Nat.mul_le_mul_left 1 this]
  exact key k
