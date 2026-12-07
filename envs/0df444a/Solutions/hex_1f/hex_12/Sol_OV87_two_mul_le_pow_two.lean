-- Prove2me | solution 1 for OV87.two_mul_le_pow_two
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-07T18:32:34.676413+00:00
-- url     : https://prove2.me/submissions/6fb0ec8f-2d2b-4f6b-aabb-1902f66aa253

import Definitions.hex_dd.hex_68.Def_OV87

open OV87 in
theorem solution : ∀ t : Nat, 2 * t ≤ 2 ^ t := by
  intro t
  induction t with
  | zero => decide
  | succ k ih =>
    cases k with
    | zero => decide
    | succ m =>
      have hpow : 2 ^ (m + 2) = 2 ^ (m + 1) + 2 ^ (m + 1) := by
        rw [Nat.pow_succ, Nat.mul_two]
      have h2 : 2 ≤ 2 ^ (m + 1) := by
        have h1 : 2 * (m + 1) ≤ 2 ^ (m + 1) := ih
        omega
      omega
