-- Prove2me | solution 1 for OV98.diagMinorSum_sym3
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T13:53:30.933463+00:00
-- url     : https://prove2.me/submissions/fe29d4ea-dbcb-4333-99eb-af75f939b73e

import Definitions.hex_4e.hex_a8.Def_OV98KostkaObstructionNonAsymptoticFock_86CB15

open OV98

theorem solution (d1 d2 d3 x y z : Int) :
    diagMinorSum 3 (sym3 d1 d2 d3 x y z) =
    3 * (d1 * d2 * d3) + d1 * (z * z) + d2 * (y * y) + d3 * (x * x) := by
  simp only [diagMinorSum, sumRange, permMat, minor, sym3]
  have hred :
      d1 * (d2 * d3 + z * z) + (d2 * (d1 * d3 + y * y) + d3 * (d1 * d2 + x * x)) =
      3 * (d1 * d2 * d3) + d1 * (z * z) + d2 * (y * y) + d3 * (x * x) := by
    have c1 : d1 * (d2 * d3 + z * z) = d1 * d2 * d3 + d1 * (z * z) := by
      rw [Int.mul_add, Int.mul_assoc]
    have c2 : d2 * (d1 * d3 + y * y) = d1 * d2 * d3 + d2 * (y * y) := by
      rw [Int.mul_add, Int.mul_left_comm d2 d1 d3, Int.mul_assoc]
    have c3 : d3 * (d1 * d2 + x * x) = d1 * d2 * d3 + d3 * (x * x) := by
      rw [Int.mul_add, Int.mul_comm d3 (d1 * d2)]
    rw [c1, c2, c3]
    omega
  simpa using hred
