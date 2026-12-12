-- Prove2me | solution 1 for ShiftedSemigroupCore.succ_pow_ge_bernoulli
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T08:05:01.902773+00:00
-- url     : https://prove2.me/submissions/1091220a-f1c2-4363-9aff-03d2691511f5

import Definitions.hex_be.hex_69.Def_ShiftedSemigroupCore_9RP8T2
open ShiftedSemigroupCore
theorem solution (a : Nat) : ∀ n : Nat, 1 ≤ n →
    a ^ n + n * a ^ (n - 1) ≤ (a + 1) ^ n := by
  intro n hn
  obtain ⟨j, rfl⟩ : ∃ j, n = j + 1 := ⟨n-1, by omega⟩
  simp only [Nat.add_sub_cancel]
  clear hn
  induction j with
  | zero => simp
  | succ j ih =>
    have h3 := Nat.mul_le_mul_right (a+1) ih
    rw [Nat.pow_succ (a+1) (j+1)]
    rw [Nat.pow_succ a (j+1), Nat.pow_succ a j] at *
    generalize a^j = P at *
    generalize (a+1)^(j+1) = Q at *
    simp only [Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul, Nat.mul_assoc] at *
    omega
