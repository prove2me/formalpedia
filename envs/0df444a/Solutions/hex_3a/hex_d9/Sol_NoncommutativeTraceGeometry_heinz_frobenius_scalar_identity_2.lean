-- Prove2me | solution 2 for NoncommutativeTraceGeometry.heinz_frobenius_scalar_identity
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T04:17:20.438075+00:00
-- url     : https://prove2.me/submissions/1faa81ce-0a56-4ef5-a0f6-a1f1f2bb9c16

import Definitions.hex_c9.hex_1f.Def_NoncommutativeTraceGeometry_8QS8D2
import Theorems.hex_5d.hex_ad.Thm_NoncommutativeTraceGeometry_sq_nonneg

open NoncommutativeTraceGeometry

theorem solution (u v : Int) :
    (u + v) ^ 2 - 4 * u * v = (u - v) ^ 2 ∧
    0 ≤ (u + v) ^ 2 - 4 * u * v := by
  have hid : (u + v) ^ 2 - 4 * u * v = (u - v) ^ 2 := by grind
  have hsq : 0 ≤ (u - v) ^ 2 := sq_nonneg (u - v)
  exact ⟨hid, by omega⟩
