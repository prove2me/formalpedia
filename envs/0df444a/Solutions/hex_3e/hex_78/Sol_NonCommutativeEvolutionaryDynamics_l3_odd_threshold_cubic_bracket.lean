-- Prove2me | solution 1 for NonCommutativeEvolutionaryDynamics.l3_odd_threshold_cubic_bracket
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T15:51:56.24433+00:00
-- url     : https://prove2.me/submissions/5bc75109-e41a-48e7-bf27-3a75dd518544

import Definitions.hex_d8.hex_b1.Def_NonCommutativeEvolutionaryDynamics_9MQ8ES

open NonCommutativeEvolutionaryDynamics

theorem solution :
    let C3_scaled (a b : Int) : Int := a^3 + 11 * a^2 * b + 43 * a * b^2 - 63 * b^3
    let a : Int := 10559
    let b : Int := 10000
    C3_scaled 111 100 < 0 ∧
    0 < C3_scaled 112 100 ∧
    10000 * (a * b * (a^2 + 7 * b^2)) > 4005 * ((a^2 + b^2) * (a^2 + 9 * b^2)) := by
  decide
