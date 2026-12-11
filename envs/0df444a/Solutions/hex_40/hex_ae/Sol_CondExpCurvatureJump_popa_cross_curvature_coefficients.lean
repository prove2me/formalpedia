-- Prove2me | solution 1 for CondExpCurvatureJump.popa_cross_curvature_coefficients
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T03:29:20.29022+00:00
-- url     : https://prove2.me/submissions/dda8eafd-9d2a-4e8a-bdf4-f90f75293803

import Definitions.hex_08.hex_2c.Def_CondExpCurvatureJump_9RBRVW

open CondExpCurvatureJump

theorem solution :
    (1 - 1 + 1 - 1 = (0 : Int)) ∧
    (1 - 1 + 1 - 1 = (0 : Int)) ∧
    ((-1 + 1 : Int) = 0) ∧
    ((1 + 1 : Int) = 2 ∧ (1 - 1 + 2 : Int) = 2 ∧ (-1 + 1 + 2 : Int) = 2 ∧ (-1 - 1 + 2 + 2 : Int) = 2) := by decide
