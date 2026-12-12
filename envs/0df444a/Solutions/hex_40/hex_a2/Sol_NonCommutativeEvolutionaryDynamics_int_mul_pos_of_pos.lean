-- Prove2me | solution 1 for NonCommutativeEvolutionaryDynamics.int_mul_pos_of_pos
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T15:44:05.755691+00:00
-- url     : https://prove2.me/submissions/f6505580-05f8-41dc-a487-5428602a329a

import Definitions.hex_d8.hex_b1.Def_NonCommutativeEvolutionaryDynamics_9MQ8ES

open NonCommutativeEvolutionaryDynamics

theorem solution {a b : Int} (ha : 0 < a) (hb : 0 < b) : 0 < a * b :=
  Int.mul_pos ha hb
