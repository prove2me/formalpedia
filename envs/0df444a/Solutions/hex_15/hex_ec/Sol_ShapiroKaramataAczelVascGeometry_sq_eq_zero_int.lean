-- Prove2me | solution 1 for ShapiroKaramataAczelVascGeometry.sq_eq_zero_int
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-12T15:12:52.172591+00:00
-- url     : https://prove2.me/submissions/1cc4d0c6-28a4-4000-b25f-7e5428194cc1

import Definitions.hex_10.hex_59.Def_ShapiroKaramataAczelVascGeometry_9QFTM1

open ShapiroKaramataAczelVascGeometry
theorem solution {x : Int} (h : x ^ 2 = 0) : x = 0 := by
  have e : x * x = 0 := by grind
  rcases Int.mul_eq_zero.mp e with h | h <;> exact h
