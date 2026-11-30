-- Prove2me | solution 1 for CountingLinExt33.eq_8
-- status  : ACCEPTED   (prove)
-- author  : @OvermanOu
-- created : 2026-11-30T04:08:19.43914+00:00
-- url     : https://prove2.me/submissions/6e1d7edb-0938-430f-816a-6437e55e30df

import Mathlib

theorem solution (n k s : ℕ) (hk : 2 * k < n) (hs : 2 * s ≤ k) :
    Nat.choose (n - k + 2 * s + 1) (2 * s + 1) ≤ Nat.choose (n + 1) (2 * s + 1) ∧
    Nat.choose (n + 1) (2 * s + 1) ≤ Nat.choose (n + 1) (k + 1) ∧
    (k + 1) * Nat.choose (n + 1) (k + 1) = (n + 1) * Nat.choose n k := by
  refine ⟨Nat.choose_le_choose (2 * s + 1) (by omega), ?_, ?_⟩
  · have hstep : ∀ j, j ≤ k → Nat.choose (n + 1) j ≤ Nat.choose (n + 1) (j + 1) := by
      intro j hj
      have hmul : Nat.choose (n + 1) j * (j + 1) ≤ Nat.choose (n + 1) j * (n + 1 - j) :=
        Nat.mul_le_mul_left _ (by omega)
      have hcs := Nat.choose_succ_right_eq (n + 1) j
      exact Nat.le_of_mul_le_mul_right (by linarith) (Nat.succ_pos j)
    have hmono : ∀ m, m ≤ k + 1 → 2 * s + 1 ≤ m →
        Nat.choose (n + 1) (2 * s + 1) ≤ Nat.choose (n + 1) m := by
      intro m
      induction m with
      | zero => intro _ hm; omega
      | succ m ih =>
        intro hm1 hm2
        by_cases hlt : 2 * s + 1 ≤ m
        · exact (ih (by omega) hlt).trans (hstep m (by omega))
        · have heq : m + 1 = 2 * s + 1 := by omega
          rw [heq]
    exact hmono (k + 1) le_rfl (by omega)
  · linarith [Nat.add_one_mul_choose_eq n k]
