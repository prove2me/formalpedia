-- Prove2me | solution 1 for HarmonicFrameUncertainty.all_r_discrete_integral_upper
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T02:42:45.68093+00:00
-- url     : https://prove2.me/submissions/7e01f87e-0230-4b38-9807-283a58d392c9

import Definitions.hex_15.hex_d4.Def_HarmonicFrameUncertaintyCore_95V8TT
import Theorems.hex_54.hex_f2.Thm_HarmonicFrameUncertainty_odd_power_pair_bounds

open HarmonicFrameUncertainty

theorem solution (r : Nat) :
    ∀ M : Nat,
      2 ^ (2 * r + 1) * (2 * r + 1) * powSum r M + 1 ≤ (2 * M + 1) ^ (2 * r + 1)
  | 0 => by simp [powSum]
  | M + 1 => by
    have ih := solution r M
    change 2 ^ (2 * r + 1) * (2 * r + 1) * (powSum r M + (M + 1) ^ (2 * r)) + 1 ≤
      (2 * (M + 1) + 1) ^ (2 * r + 1)
    rw [Nat.mul_add (2 ^ (2 * r + 1) * (2 * r + 1))]
    have hstep := (odd_power_pair_bounds (2 * M + 1) r).1
    have h2 : 2 * M + 1 + 1 = 2 * (M + 1) := by omega
    have h3 : 2 * M + 1 + 2 = 2 * (M + 1) + 1 := by omega
    rw [h2, h3] at hstep
    have hpow : 2 ^ (2 * r + 1) * (2 * r + 1) * (M + 1) ^ (2 * r) =
        2 * (2 * r + 1) * (2 * (M + 1)) ^ (2 * r) := by
      rw [Nat.mul_pow, Nat.pow_succ, Nat.mul_comm (2 ^ (2 * r)) 2]
      rw [Nat.mul_assoc 2, Nat.mul_comm (2 ^ (2 * r)) (2 * r + 1),
          ← Nat.mul_assoc 2, Nat.mul_assoc (2 * (2 * r + 1))]
    rw [hpow]
    omega
