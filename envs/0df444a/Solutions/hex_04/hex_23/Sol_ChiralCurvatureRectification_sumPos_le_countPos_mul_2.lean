-- Prove2me | solution 2 for ChiralCurvatureRectification.sumPos_le_countPos_mul
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T10:03:11.903556+00:00
-- url     : https://prove2.me/submissions/4276a63f-0c11-4f3f-8908-0f2fc44879fb

import Definitions.hex_ef.hex_57.Def_ChiralCurvatureRectification_8BF9FQ

open ChiralCurvatureRectification ChiralCurvatureRectification.ZOmega ZOmega

theorem solution (L : List Int) (M : Int)
    (hub : ∀ x ∈ L, x ≤ M) :
    sumPos L ≤ (countPos L : Int) * M := by
  induction L with
  | nil => simp [sumPos, countPos]
  | cons x xs ih =>
    have hx : x ≤ M := hub x (by simp)
    have hxs : sumPos xs ≤ (countPos xs : Int) * M := ih (fun y hy => hub y (by simp [hy]))
    simp only [sumPos, countPos, Int.natCast_add]
    split
    · grind
    · grind
