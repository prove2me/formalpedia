-- Prove2me | solution 1 for WignerRenyiHermite.t26_clifford_parabola_completed_square
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T23:25:37.452256+00:00
-- url     : https://prove2.me/submissions/ab547d41-99a6-4b60-96b2-cad09dfb3d3a

import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Definitions.hex_d1.hex_e2.Def_WignerRenyiHermiteHouseholder_8NBVZC

open WignerRenyiHermite WignerRenyiHermite.PExpr

theorem solution (N num den : Int) :
    N * (N - 1) * num ^ 2 + N * (den - num) ^ 2 - (N - 1) * den ^ 2
    = (N * num - den) ^ 2 := by ring
