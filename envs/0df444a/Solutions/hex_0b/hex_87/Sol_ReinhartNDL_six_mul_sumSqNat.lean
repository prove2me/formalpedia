-- Prove2me | solution 1 for ReinhartNDL.six_mul_sumSqNat
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T00:40:42.386388+00:00
-- url     : https://prove2.me/submissions/18723d74-35be-4bc5-990c-2fa02dc4ab4b

import Definitions.hex_34.hex_95.Def_ReinhartNormalizedDistanceLaplacianCore_8JDTRK

open ReinhartNDL

theorem solution (n : Nat) :
    6 * sumSqNat n + 3 * (n * n) = 2 * (n * n * n) + n := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [sumSqNat]
    rw [Nat.mul_add 6]
    have ha : (k + 1) * (k + 1) = k * k + 2 * k + 1 := by
      rw [Nat.add_mul k 1 (k + 1), Nat.mul_add k k 1, Nat.one_mul]; omega
    have hb : (k + 1) * (k + 1) * (k + 1) = k * k * k + 3 * (k * k) + 3 * k + 1 := by
      rw [ha, Nat.mul_add _ k 1, Nat.mul_one, Nat.add_mul, Nat.add_mul, Nat.one_mul]
      have h2k : 2 * k * k = 2 * (k * k) := Nat.mul_assoc 2 k k
      rw [h2k]; omega
    rw [hb, ha]
    omega
