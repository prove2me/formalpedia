-- Prove2me | solution 2 for DrgCeilingBreakersTwistedGrassmann.twisted_grassmann_strict_galois_separation_all_qe
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T03:33:27.354433+00:00
-- url     : https://prove2.me/submissions/c0cb86bd-1da2-4d7b-b342-238242f3acd4

import Mathlib.Tactic
import Definitions.hex_c7.hex_22.Def_DrgCeilingBreakersTwistedGrassmann_9E5S2S
open DrgCeilingBreakersTwistedGrassmann

theorem solution (q A x : Int) :
    let k := q * A * (q * A + 1)
    let a1 := q * q * A + q * A - 1
    let c2 := (q + 1) * (q + 1)
    let x_big := q * q * A - 1
    4 * (x * (x - a1) - x_big * (x_big - a1)) =
      4 * twistedGaloisPoly q A x - 4 * (q * A + q + 1) * x +
      4 * (q * q * q * A * A + q * q * q * A - q * A - q - 1) ∧
    (2 * x > a1 → x < x_big → bsmExcNum k a1 c2 x < bsmExcNum k a1 c2 x_big) := by
  intro k a1 c2 x_big
  constructor
  · simp only [a1, x_big, twistedGaloisPoly]; ring
  · intro h1 h2
    unfold bsmExcNum
    nlinarith
