-- Prove2me | solution 1 for ChiralCurvatureRectification.sumPos_le_countPos_mul
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T10:00:51.290061+00:00
-- url     : https://prove2.me/submissions/487e480c-bd17-49c8-82aa-eb8acb7c3b9a

import Mathlib
import Definitions.hex_ef.hex_57.Def_ChiralCurvatureRectification_8BF9FQ

open ChiralCurvatureRectification ChiralCurvatureRectification.ZOmega ZOmega

theorem solution (L : List Int) (M : Int)
    (hub : ∀ x ∈ L, x ≤ M) :
    sumPos L ≤ (countPos L : Int) * M := by
  induction L with
  | nil => simp [sumPos, countPos]
  | cons y ys ih =>
    have h1 := hub y (by simp)
    have := ih (fun x hx => hub x (by simp [hx]))
    simp only [sumPos, countPos]
    push_cast
    split_ifs <;> nlinarith
