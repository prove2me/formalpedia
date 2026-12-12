-- Prove2me | solution 1 for PEnergyVectorChromaticSharp.int_pow_add
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T01:23:03.503991+00:00
-- url     : https://prove2.me/submissions/399ec458-652f-45ce-b995-3e9492c3b677

import Definitions.hex_36.hex_f6.Def_PEnergyVectorChromaticSharp_908RN5

open PEnergyVectorChromaticSharp

theorem solution (x : Int) (m : Nat) : ∀ n : Nat, x ^ (m + n) = x ^ m * x ^ n
  | 0 => by simp only [Nat.add_zero, Int.pow_zero, Int.mul_one]
  | n + 1 => by
      rw [← Nat.add_assoc, Int.pow_succ, Int.pow_succ, solution x m n]; ac_rfl
