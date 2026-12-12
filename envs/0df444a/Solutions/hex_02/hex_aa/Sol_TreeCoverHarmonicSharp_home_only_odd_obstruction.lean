-- Prove2me | solution 1 for TreeCoverHarmonicSharp.home_only_odd_obstruction
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T18:04:32.114336+00:00
-- url     : https://prove2.me/submissions/ecefc55d-6852-4a99-a1b7-b1d471d4aacd

import Definitions.hex_59.hex_58.Def_TreeCoverHarmonicSharp_8QCSM9

open TreeCoverHarmonicSharp

theorem solution (m : Nat) (hm : 1 ≤ m) :
    2 * m + 1 < 2 * (m + 1) ∧
    2 * (m * (2 * m) - 2 * m) < (2 * m) * (2 * m - 1) := by
  constructor
  · omega
  · cases m with
    | zero => omega
    | succ k =>
      have hsub1 : (k + 1) * (2 * (k + 1)) - 2 * (k + 1) = 2 * k * (k + 1) := by
        have e1 : (k + 1) * (2 * (k + 1)) = 2 * k * (k + 1) + 2 * (k + 1) := by
          rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm k (2 * (k + 1)), Nat.mul_assoc]
          rw [Nat.mul_comm (k + 1) k, ← Nat.mul_assoc 2 k (k + 1)]
        omega
      have hsub2 : 2 * (k + 1) - 1 = 2 * k + 1 := by omega
      rw [hsub1, hsub2]
      have hlhs : 2 * (2 * k * (k + 1)) = 4 * (k * k) + 4 * k := by
        rw [Nat.mul_add, Nat.mul_one, Nat.mul_add, Nat.mul_assoc]
        have : 2 * (2 * k * k) = 4 * (k * k) := by
          rw [Nat.mul_assoc 2 k k, ← Nat.mul_assoc 2 2 (k * k)]
        omega
      have hrhs : 2 * (k + 1) * (2 * k + 1) = 4 * (k * k) + 6 * k + 2 := by
        have e1 : 2 * (k + 1) = 2 * k + 2 := by omega
        rw [e1, Nat.add_mul, Nat.mul_add, Nat.mul_add]
        have e2 : 2 * k * (2 * k) = 4 * (k * k) := by
          rw [Nat.mul_assoc 2 k (2 * k), Nat.mul_comm k (2 * k), Nat.mul_assoc 2 k k]
          rw [← Nat.mul_assoc 2 2 (k * k)]
        omega
      omega
