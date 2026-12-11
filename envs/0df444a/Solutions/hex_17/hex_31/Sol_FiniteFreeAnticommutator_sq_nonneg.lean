-- Prove2me | solution 1 for FiniteFreeAnticommutator.sq_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T20:35:46.532437+00:00
-- url     : https://prove2.me/submissions/69c6523c-5cc4-4ff6-bf29-be60c695b539

import Mathlib.Tactic.Linarith

theorem solution (x : Int) : 0 ≤ x * x := mul_self_nonneg x
