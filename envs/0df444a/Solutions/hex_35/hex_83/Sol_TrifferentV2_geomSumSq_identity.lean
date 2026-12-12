-- Prove2me | solution 1 for TrifferentV2.geomSumSq_identity
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T18:34:34.868615+00:00
-- url     : https://prove2.me/submissions/eab34205-dad9-48b6-ad6a-3b708d2260a0

import Definitions.hex_75.hex_a9.Def_TrifferentV2_9S3TDX

open TrifferentV2 TrifferentV2.F9

theorem solution (u v m : Nat) (huv : u ≤ v) :
    (v ^ 2 - u ^ 2) * geomSumSq u v m + u ^ (2 * m) = v ^ (2 * m) := by
  have huv2 : u ^ 2 ≤ v ^ 2 := Nat.pow_le_pow_left huv 2
  induction m with
  | zero => simp [geomSumSq]
  | succ m ih =>
    simp only [geomSumSq]
    have hpow_u : u ^ (2 * (m + 1)) = u ^ (2 * m) * u ^ 2 := by
      rw [Nat.mul_add, Nat.mul_one, Nat.pow_add]
    have hpow_v : v ^ (2 * (m + 1)) = v ^ (2 * m) * v ^ 2 := by
      rw [Nat.mul_add, Nat.mul_one, Nat.pow_add]
    have hu_le : u ^ (2 * m) ≤ v ^ (2 * m) := Nat.pow_le_pow_left huv (2 * m)
    rw [hpow_u, hpow_v]
    have hih_v := congrArg (· * v ^ 2) ih
    have hdiff : (v ^ 2 - u ^ 2) * u ^ (2 * m) + u ^ (2 * m) * u ^ 2 = u ^ (2 * m) * v ^ 2 := by
      have h1 : (v ^ 2 - u ^ 2) * u ^ (2 * m) + u ^ 2 * u ^ (2 * m) = v ^ 2 * u ^ (2 * m) := by
        rw [← Nat.add_mul, Nat.sub_add_cancel huv2]
      grind
    calc (v ^ 2 - u ^ 2) * (geomSumSq u v m * v ^ 2 + u ^ (2 * m)) + u ^ (2 * m) * u ^ 2
        = ((v ^ 2 - u ^ 2) * geomSumSq u v m) * v ^ 2 +
          ((v ^ 2 - u ^ 2) * u ^ (2 * m) + u ^ (2 * m) * u ^ 2) := by grind
      _ = ((v ^ 2 - u ^ 2) * geomSumSq u v m) * v ^ 2 + u ^ (2 * m) * v ^ 2 := by rw [hdiff]
      _ = ((v ^ 2 - u ^ 2) * geomSumSq u v m + u ^ (2 * m)) * v ^ 2 := by rw [Nat.add_mul]
      _ = v ^ (2 * m) * v ^ 2 := hih_v
