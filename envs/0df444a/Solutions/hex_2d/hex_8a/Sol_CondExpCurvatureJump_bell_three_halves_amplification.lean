-- Prove2me | solution 1 for CondExpCurvatureJump.bell_three_halves_amplification
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T03:30:28.538372+00:00
-- url     : https://prove2.me/submissions/ba228c33-5b3b-4c13-984a-02f2279bf8d7

import Definitions.hex_08.hex_2c.Def_CondExpCurvatureJump_9RBRVW

open CondExpCurvatureJump

theorem solution (d : Int) :
    2 * (-3 * (d - 2)) = 3 * (2 * (-(d - 2))) := by
  grind
