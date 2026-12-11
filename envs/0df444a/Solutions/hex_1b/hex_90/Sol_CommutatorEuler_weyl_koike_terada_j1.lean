-- Prove2me | solution 1 for CommutatorEuler.weyl_koike_terada_j1
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T10:15:09.759339+00:00
-- url     : https://prove2.me/submissions/30ec5cb7-04a7-4ff2-bd47-151424bf9894

import Definitions.hex_a6.hex_4b.Def_CommutatorEuler_824AEH

open CommutatorEuler

theorem solution (d : Int) :
    (2 * (d * d) - (d * (d - 1) + 2)) = (d - 1) * (d + 2) ∧
    (d + 2) * (2 * ((d - 1) * (d + 1))) = 2 * (d + 1) * ((d - 1) * (d + 2)) := by
  constructor
  · simp only [Int.mul_sub, Int.mul_add, Int.sub_mul]
    omega
  · ac_rfl
