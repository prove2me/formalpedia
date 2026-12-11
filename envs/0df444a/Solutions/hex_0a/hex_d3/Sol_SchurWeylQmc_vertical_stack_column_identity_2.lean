-- Prove2me | solution 2 for SchurWeylQmc.vertical_stack_column_identity
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T22:11:04.005473+00:00
-- url     : https://prove2.me/submissions/5543437c-5188-4ff7-b682-04c50fe46090

import Definitions.hex_27.hex_b2.Def_SchurWeylQmc_9VE9T0

open SchurWeylQmc

theorem solution (u v : Int) :
    (u + v) * (u + v - 1) - u * (u - 1) - v * (v - 1) = 2 * u * v := by
  grind
