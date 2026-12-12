-- Prove2me | solution 1 for NoncommutativeTraceGeometry.kubo_ando_carlson_lower_third_loewner
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T04:20:10.738732+00:00
-- url     : https://prove2.me/submissions/717b7d59-8ced-4c54-9fe9-a069b0f930d8

import Mathlib
import Definitions.hex_c9.hex_1f.Def_NoncommutativeTraceGeometry_8QS8D2

open NoncommutativeTraceGeometry

theorem solution
    (x G L M : Int) (hx : 0 ≤ x) (hGL : G ≤ L) (hCarlson : 3 * L ≤ M + 2 * G) :
    x * (10080 + 5040 + 2520 * x ^ 2 + 210 * x ^ 4 + 7 * x ^ 6)
      - 3 * (5040 * x + 840 * x ^ 3 + 42 * x ^ 5 + x ^ 7)
      = 4 * x ^ 5 * (21 + x ^ 2) ∧
    0 ≤ 4 * x ^ 5 * (21 + x ^ 2) ∧
    2 * (L - G) ≤ M - L ∧
    0 ≤ M - L := by
  refine ⟨by ring, by positivity, by linarith, by linarith⟩
