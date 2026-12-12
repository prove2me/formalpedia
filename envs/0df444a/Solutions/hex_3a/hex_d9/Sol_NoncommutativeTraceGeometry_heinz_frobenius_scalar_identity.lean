-- Prove2me | solution 1 for NoncommutativeTraceGeometry.heinz_frobenius_scalar_identity
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T04:16:20.326409+00:00
-- url     : https://prove2.me/submissions/4bda2a0f-9b66-4a69-ad40-7950a185836c

import Mathlib
import Definitions.hex_c9.hex_1f.Def_NoncommutativeTraceGeometry_8QS8D2

open NoncommutativeTraceGeometry

theorem solution (u v : Int) :
    (u + v) ^ 2 - 4 * u * v = (u - v) ^ 2 ∧
    0 ≤ (u + v) ^ 2 - 4 * u * v := by
  constructor <;> nlinarith [sq_nonneg (u - v)]
