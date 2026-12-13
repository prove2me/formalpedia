-- Prove2me | Definitions.hex_e0.hex_97.Def_VSubmissionOAICombinatoricsProgressionColoringTernarySign
-- name    : VSubmissionOAICombinatoricsProgressionColoringTernarySign
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-13T07:16:34.170787+00:00
-- url     : https://prove2.me/theorems/e0976faf-0061-5fd7-bdf5-85205c2c7673
-- title:
--   Van der Waerden module Submission.OAI.Combinatorics.ProgressionColoring.TernarySign
-- statement:
--   Module `Submission.OAI.Combinatorics.ProgressionColoring.TernarySign` of the uniform van der Waerden lower-bound construction (anchored repeats; every real coefficient c<1/8 works with a threshold uniform in the number of colors). Definitions and proved lemmas from mvp593/math van-der-waerden, retargeted to Lean v4.33.1.
-- source:
--   mvp593/math van-der-waerden/publish (Apache-2.0). Retargeted v4.34.1->v4.33.1 (Basic imports, ite/dite/prod renames incl. GroupWithZero import, convert and gcongr fixes).

import Mathlib
import Mathlib.Data.Fin.Basic

namespace OAI

/-! Ternary real comparisons, shared independently of arrangement counting. -/

noncomputable section

namespace QuantitativeVanDerWaerden

/-- Literal signs: `0` is negative, `1` is zero, and `2` is positive. -/
def ternarySign (x : ℝ) : Fin 3 :=
  if x < 0 then 0 else if 0 < x then 2 else 1

@[simp] theorem ternarySign_eq_zero (x : ℝ) : ternarySign x = 0 ↔ x < 0 := by
  rcases lt_trichotomy x 0 with hx | hx | hx
  · simp [ternarySign, hx]
  · simp [hx, ternarySign]
  · simp [ternarySign, hx, not_lt.mpr hx.le]

@[simp] theorem ternarySign_eq_one (x : ℝ) : ternarySign x = 1 ↔ x = 0 := by
  rcases lt_trichotomy x 0 with hx | hx | hx
  · simp [ternarySign, hx, ne_of_lt hx]
  · simp [hx, ternarySign]
  · simp [ternarySign, hx, not_lt.mpr hx.le, ne_of_gt hx]

@[simp] theorem ternarySign_eq_two (x : ℝ) : ternarySign x = 2 ↔ 0 < x := by
  rcases lt_trichotomy x 0 with hx | hx | hx
  · simp [ternarySign, hx, not_lt.mpr hx.le]
  · simp [hx, ternarySign]
  · simp [ternarySign, hx, not_lt.mpr hx.le]

end QuantitativeVanDerWaerden

end

end OAI


