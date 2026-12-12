-- Prove2me | solution 2 for ShiftedSemigroupCore.succ_pow_ge_bernoulli
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T08:05:19.433549+00:00
-- url     : https://prove2.me/submissions/13990206-87bf-4f9a-9894-37a30b55a389

import Definitions.hex_be.hex_69.Def_ShiftedSemigroupCore_9RP8T2

open ShiftedSemigroupCore

theorem solution (a : Nat) : ∀ n : Nat, 1 ≤ n →
    a ^ n + n * a ^ (n - 1) ≤ (a + 1) ^ n := by
  intro n hn
  induction n with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero => simp
    | succ k =>
      have hih := ih (by omega)
      have hmul : (a ^ (k + 1) + (k + 1) * a ^ k) * (a + 1) ≤ (a + 1) ^ (k + 1) * (a + 1) :=
        Nat.mul_le_mul_right (a + 1) hih
      have hexp : (a ^ (k + 1) + (k + 1) * a ^ k) * (a + 1) =
                  a ^ (k + 2) + (k + 2) * a ^ (k + 1) + (k + 1) * a ^ k := by
        rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.mul_one, Nat.mul_one]
        have hp1 : a ^ (k + 1) * a = a ^ (k + 2) := rfl
        have hp2 : (k + 1) * a ^ k * a = (k + 1) * a ^ (k + 1) := by
          rw [Nat.mul_assoc]; rfl
        have hadd : (k + 1) * a ^ (k + 1) + a ^ (k + 1) = (k + 2) * a ^ (k + 1) :=
          (Nat.succ_mul (k + 1) (a ^ (k + 1))).symm
        omega
      have hrhs_pow : (a + 1) ^ (k + 1) * (a + 1) = (a + 1) ^ (k + 2) := rfl
      rw [hexp, hrhs_pow] at hmul
      have hsub : k + 1 + 1 - 1 = k + 1 := by omega
      rw [hsub]
      have hgoal : a ^ (k + 1 + 1) = a ^ (k + 2) := rfl
      have hgoal2 : (a + 1) ^ (k + 1 + 1) = (a + 1) ^ (k + 2) := rfl
      have hgoal3 : (k + 1 + 1) * a ^ (k + 1) = (k + 2) * a ^ (k + 1) := rfl
      rw [hgoal, hgoal2, hgoal3]
      omega
