-- Prove2me | solution 6 for CoadjointFlagSync.mul_pair_sq
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T06:44:32.772743+00:00
-- url     : https://prove2.me/submissions/5d73569a-f95a-4ead-b473-3d5be9d2809e

import Definitions.hex_25.hex_e2.Def_CoadjointFlagSync_8A3965

open CoadjointFlagSync CoadjointFlagSync.ZSqrt5 ZSqrt5

theorem solution (p q : Int) : (p * q) * (p * q) = (p * p) * (q * q) := by
  rw [Int.mul_assoc p q (p * q), ← Int.mul_assoc q p q, Int.mul_comm q p,
      Int.mul_assoc p q q, ← Int.mul_assoc p p (q * q)]
