-- Prove2me | solution 2 for ShapiroKaramataAczelVascGeometry.sq_eq_zero_int
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T15:13:27.459718+00:00
-- url     : https://prove2.me/submissions/3750e750-2629-4c02-9cc4-889b46bdf379

import Definitions.hex_10.hex_59.Def_ShapiroKaramataAczelVascGeometry_9QFTM1

open ShapiroKaramataAczelVascGeometry

theorem solution {x : Int} (h : x ^ 2 = 0) : x = 0 := by
  by_cases hx : x = 0
  · exact hx
  · have hpos : 0 < x ^ 2 := by
      have hsq : x ^ 2 = x * x := by grind
      rw [hsq]
      by_cases hlt : 0 < x
      · exact Int.mul_pos hlt hlt
      · have hneg : 0 < -x := by omega
        have hm : 0 < (-x) * (-x) := Int.mul_pos hneg hneg
        have heq : (-x) * (-x) = x * x := by grind
        omega
    omega
