-- Prove2me | solution 1 for CondExpCurvatureJump.bell_two_square_master_sos
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T03:29:26.743038+00:00
-- url     : https://prove2.me/submissions/fd7c7428-2d82-41ce-84b3-e040524603d8

import Definitions.hex_08.hex_2c.Def_CondExpCurvatureJump_9RBRVW

open CondExpCurvatureJump

theorem solution (d a b : Int) :
    4 * d * bellG2Cleared d a b + 3 * (d - 2) * bellG1Cleared d a =
      4 * d * bellSosRHS d a b := by
  unfold bellG2Cleared bellG1Cleared bellSosRHS
  grind
