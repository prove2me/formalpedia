-- Prove2me | solution 1 for PolyReconfigCore.sq_eq_zero_iff
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-08T23:19:42.705358+00:00
-- url     : https://prove2.me/submissions/4c99ae55-f9f2-4eea-b886-d26c0754e1d4

import Definitions.hex_cc.hex_32.Def_PolyReconfigCore_8W0SRK

open PolyReconfigCore

theorem solution (z : Int) : z * z = 0 ↔ z = 0 := by
  constructor
  · intro hz
    by_cases h0 : z = 0
    · exact h0
    · by_cases hpos : 0 < z
      · have := Int.mul_pos hpos hpos; omega
      · have hneg : 0 < -z := by omega
        have hp := Int.mul_pos hneg hneg
        rw [Int.neg_mul_neg] at hp; omega
  · intro h0; subst h0; rfl
