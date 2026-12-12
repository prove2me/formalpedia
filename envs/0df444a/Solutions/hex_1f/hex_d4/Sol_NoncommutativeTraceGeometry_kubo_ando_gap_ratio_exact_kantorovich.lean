-- Prove2me | solution 1 for NoncommutativeTraceGeometry.kubo_ando_gap_ratio_exact_kantorovich
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T04:19:27.007349+00:00
-- url     : https://prove2.me/submissions/0d3ec506-ef52-4e45-b129-bd4162e5202a

import Mathlib
import Definitions.hex_c9.hex_1f.Def_NoncommutativeTraceGeometry_8QS8D2

open NoncommutativeTraceGeometry

theorem solution
    (s u r : Int)
    (hlo : s ≤ r * u) (hhi : u ≤ r * s) :
    let mMinusG := (s - u) ^ 2 * (s ^ 2 + u ^ 2)
    let gMinusH := 2 * s * u * (s - u) ^ 2
    gMinusH ≤ mMinusG ∧
    2 * r * mMinusG ≤ (r ^ 2 + 1) * gMinusH := by
  intro m g
  constructor
  · simp only [m, g]; nlinarith [mul_nonneg (sq_nonneg (s - u)) (sq_nonneg (s - u))]
  · simp only [m, g]
    have h1 : r * (s ^ 2 + u ^ 2) ≤ (r ^ 2 + 1) * (s * u) := by
      nlinarith [mul_nonneg (sub_nonneg.2 hlo) (sub_nonneg.2 hhi)]
    nlinarith [mul_nonneg (sq_nonneg (s - u)) (sub_nonneg.2 h1)]
