-- Prove2me | solution 1 for NonCommutativeEvolutionaryDynamics.valley_gp0_discriminant_and_bracket
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T15:52:29.406968+00:00
-- url     : https://prove2.me/submissions/50bda6d1-d44a-45f8-aa94-3256fbf5b1e6

import Definitions.hex_d8.hex_b1.Def_NonCommutativeEvolutionaryDynamics_9MQ8ES

open NonCommutativeEvolutionaryDynamics

theorem solution :
    let b : Int := -3
    let c : Int := 4
    let d : Int := -3
    let disc : Int := b*b*c*c - 4*c*c*c - 4*b*b*b*d - 27*d*d + 18*b*c*d
    disc = -31 ∧
    chiKv_1021 168 100 < 0 ∧
    0 < chiKv_1021 169 100 ∧
    3 * 169 - 300 < 2 * 104 := by
  decide
