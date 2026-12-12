-- Prove2me | solution 1 for NoncommutativeTraceGeometry.two_param_alt_beats_single_kantorovich
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T04:16:35.69304+00:00
-- url     : https://prove2.me/submissions/3b613025-6930-4be1-8f19-11111190431d

import Definitions.hex_c9.hex_1f.Def_NoncommutativeTraceGeometry_8QS8D2
import Theorems.hex_90.hex_7a.Thm_NoncommutativeTraceGeometry_sq_pos

open NoncommutativeTraceGeometry

theorem solution
    (kA kB : Int) (hkA : 1 < kA) (hkB : 1 < kB) :
    (kA - 1) ^ 2 * (kB - 1) ^ 2 < (kA ^ 2 + 1) * (kB - 1) ^ 2 ∧
    (kA - 1) ^ 2 * (kB - 1) ^ 2 < (kB ^ 2 + 1) * (kA - 1) ^ 2 := by
  have hA : (kA ^ 2 + 1) - (kA - 1) ^ 2 = 2 * kA := by grind
  have hB : (kB ^ 2 + 1) - (kB - 1) ^ 2 = 2 * kB := by grind
  have hpA : 0 < (kA - 1) ^ 2 := sq_pos (by omega)
  have hpB : 0 < (kB - 1) ^ 2 := sq_pos (by omega)
  have hd1 : (kA ^ 2 + 1) * (kB - 1) ^ 2 - (kA - 1) ^ 2 * (kB - 1) ^ 2 = 2 * kA * (kB - 1) ^ 2 := by grind
  have hd2 : (kB ^ 2 + 1) * (kA - 1) ^ 2 - (kA - 1) ^ 2 * (kB - 1) ^ 2 = 2 * kB * (kA - 1) ^ 2 := by grind
  have hpos1 : 0 < 2 * kA * (kB - 1) ^ 2 := by
    have : 0 < kA * (kB - 1) ^ 2 := Int.mul_pos (by omega) hpB
    have : 2 * kA * (kB - 1) ^ 2 = 2 * (kA * (kB - 1) ^ 2) := by grind
    omega
  have hpos2 : 0 < 2 * kB * (kA - 1) ^ 2 := by
    have : 0 < kB * (kA - 1) ^ 2 := Int.mul_pos (by omega) hpA
    have : 2 * kB * (kA - 1) ^ 2 = 2 * (kB * (kA - 1) ^ 2) := by grind
    omega
  exact ⟨by omega, by omega⟩
