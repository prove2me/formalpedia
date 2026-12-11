-- Prove2me | solution 1 for CondExpCurvatureJump.sq_nonneg_int
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T03:28:07.692543+00:00
-- url     : https://prove2.me/submissions/48a8dba6-7495-4bfe-9c1c-e6fac1979da3

import Definitions.hex_08.hex_2c.Def_CondExpCurvatureJump_9RBRVW

open CondExpCurvatureJump

theorem solution (x : Int) : 0 ≤ x * x := by
  cases Int.le_total 0 x with
  | inl h => exact Int.mul_nonneg h h
  | inr h =>
    have h1 : 0 ≤ -x := by omega
    have h2 : (-x) * (-x) = x * x := by grind
    rw [← h2]
    exact Int.mul_nonneg h1 h1
