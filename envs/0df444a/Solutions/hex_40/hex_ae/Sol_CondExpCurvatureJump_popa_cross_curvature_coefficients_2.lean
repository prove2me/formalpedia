-- Prove2me | solution 2 for CondExpCurvatureJump.popa_cross_curvature_coefficients
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T03:31:13.693696+00:00
-- url     : https://prove2.me/submissions/41211617-f3d0-47df-8cae-bba45118c4ad

import Definitions.hex_08.hex_2c.Def_CondExpCurvatureJump_9RBRVW

open CondExpCurvatureJump

theorem solution :
    -- On X1^2 in N1: E0=E2, E1=id -> (E0 - E2 + E1 - id) = 0
    (1 - 1 + 1 - 1 = (0 : Int)) ∧
    -- On X2^2 in N2: E0=E1, E2=id -> (E0 - E1 + E2 - id) = 0
    (1 - 1 + 1 - 1 = (0 : Int)) ∧
    -- On X1*Xp: E1=0, E0=0 -> (-E2 - id) + (+E2 + id) = 0
    ((-1 + 1 : Int) = 0) ∧
    -- On Xp^2: (E0 - E2 + E1 - id) + (E0 - E1 + E2 - id) + 2*(E1 + id) + 2*(E2 + id)
    --        = 2*E0 + 2*E1 + 2*E2 + 2*id
    ((1 + 1 : Int) = 2 ∧ (1 - 1 + 2 : Int) = 2 ∧ (-1 + 1 + 2 : Int) = 2 ∧ (-1 - 1 + 2 + 2 : Int) = 2) := by
  omega
