-- Prove2me | solution 2 for QuditBH.int_sq_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T15:02:51.55802+00:00
-- url     : https://prove2.me/submissions/6fd65b4d-4f98-436d-9f43-e408549cda29

import Definitions.hex_ff.hex_42.Def_QuditBH_8X0BP3

open QuditBH

theorem solution (a : Int) : 0 <= a * a := by
  cases Int.le_total 0 a with
  | inl h => exact Int.mul_nonneg h h
  | inr h =>
    have heq : a * a = (-a) * (-a) := (Int.neg_mul_neg a a).symm
    rw [heq]
    exact Int.mul_nonneg (by omega) (by omega)
