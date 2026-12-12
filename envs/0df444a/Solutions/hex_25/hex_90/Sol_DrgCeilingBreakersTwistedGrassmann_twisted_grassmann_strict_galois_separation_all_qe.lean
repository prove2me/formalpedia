-- Prove2me | solution 1 for DrgCeilingBreakersTwistedGrassmann.twisted_grassmann_strict_galois_separation_all_qe
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T03:30:58.4566+00:00
-- url     : https://prove2.me/submissions/75967e86-ea0d-4452-98c1-f9543eaea4c7

import Definitions.hex_c7.hex_22.Def_DrgCeilingBreakersTwistedGrassmann_9E5S2S
import Theorems.hex_00.hex_ac.Thm_DrgCeilingBreakersTwistedGrassmann_mul_pos_of_pos_pos

open DrgCeilingBreakersTwistedGrassmann

theorem solution (q A x : Int) :
    let k := q * A * (q * A + 1)
    let a1 := q * q * A + q * A - 1
    let c2 := (q + 1) * (q + 1)
    let x_big := q * q * A - 1
    -- Exact Z[x] ring identity reducing 4*c2*(f(x) - f(x_big)) modulo P_{q,e}(x):
    4 * (x * (x - a1) - x_big * (x_big - a1)) =
      4 * twistedGaloisPoly q A x - 4 * (q * A + q + 1) * x +
      4 * (q * q * q * A * A + q * q * q * A - q * A - q - 1) ∧
    -- Monotonicity identity: for any x with a1/2 < x < x_big, f(x) < f(x_big)
    (2 * x > a1 → x < x_big → bsmExcNum k a1 c2 x < bsmExcNum k a1 c2 x_big) := by
  dsimp only [twistedGaloisPoly, bsmExcNum]
  constructor
  · grind
  · intro hlo hhi
    have hfac :
        (4 * (q * q * A - 1) * ((q * q * A - 1) - (q * q * A + q * A - 1)) +
          2 * (q * A * (q * A + 1)) * ((q + 1) * (q + 1) - 2)) -
        (4 * x * (x - (q * q * A + q * A - 1)) +
          2 * (q * A * (q * A + 1)) * ((q + 1) * (q + 1) - 2)) =
        4 * ((q * q * A - 1) - x) * ((q * q * A - 1) + x - (q * q * A + q * A - 1)) := by
      grind
    have hp1 : (q * q * A - 1) - x > 0 := by omega
    have hp2 : (q * q * A - 1) + x - (q * q * A + q * A - 1) > 0 := by omega
    have hpos : 4 * ((q * q * A - 1) - x) * ((q * q * A - 1) + x - (q * q * A + q * A - 1)) > 0 :=
      mul_pos_of_pos_pos (mul_pos_of_pos_pos (by omega) hp1) hp2
    omega
