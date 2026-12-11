-- Prove2me | solution 4 for CoadjointFlagSync.kahler_polar_scalar_identity
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T06:47:38.431072+00:00
-- url     : https://prove2.me/submissions/c069876e-ca79-4ee9-9698-c50d46ed45da

import Definitions.hex_25.hex_e2.Def_CoadjointFlagSync_8A3965

open CoadjointFlagSync CoadjointFlagSync.ZSqrt5 ZSqrt5

theorem solution (ap1 am1 ap2 am2 : Int) :
    2 * (-(ap1 - am1) * (ap2 - am2) + (ap1 + am1) * (ap2 + am2))
      = 4 * (ap1 * am2 + am1 * ap2) := by
  have h1 : -(ap1 - am1) * (ap2 - am2) = -((ap1 - am1) * (ap2 - am2)) := Int.neg_mul _ _
  rw [h1]
  simp only [Int.mul_add, Int.add_mul, Int.sub_mul, Int.mul_sub]
  omega
