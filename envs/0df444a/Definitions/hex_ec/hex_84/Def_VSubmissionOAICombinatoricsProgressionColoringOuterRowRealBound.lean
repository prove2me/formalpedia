-- Prove2me | Definitions.hex_ec.hex_84.Def_VSubmissionOAICombinatoricsProgressionColoringOuterRowRealBound
-- name    : VSubmissionOAICombinatoricsProgressionColoringOuterRowRealBound
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-13T07:58:47.374232+00:00
-- url     : https://prove2.me/theorems/ec8466de-6d9d-580a-a0a7-f33daf334597
-- title:
--   Van der Waerden module Submission.OAI.Combinatorics.ProgressionColoring.OuterRowRealBound
-- statement:
--   Module `Submission.OAI.Combinatorics.ProgressionColoring.OuterRowRealBound` of the uniform van der Waerden lower-bound construction (anchored repeats; every real coefficient c<1/8 works with a threshold uniform in the number of colors). Definitions and proved lemmas from mvp593/math van-der-waerden, retargeted to Lean v4.33.1.
-- source:
--   mvp593/math van-der-waerden/publish (Apache-2.0). Retargeted v4.34.1->v4.33.1 (Basic imports, ite/dite/prod renames incl. GroupWithZero import, convert and gcongr fixes).

import Mathlib
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

namespace OAI

/-!
# A real lower bound for integer row sizes

The natural-number row bound `m / 10 ≤ n` implies a real lower bound with
an absolute loss of one, suitable for the exponential incidence estimates.
-/

namespace QuantitativeVanDerWaerden

/-- Losing one converts the floored row-size bound to a strict real bound. -/
theorem real_div_ten_sub_one_lt {m n : ℕ} (h : m / 10 ≤ n) :
    (m : ℝ) / 10 - 1 < (n : ℝ) := by
  have hnat : m ≤ 10 * n + 9 := by omega
  have hreal : (m : ℝ) ≤ 10 * (n : ℝ) + 9 := by exact_mod_cast hnat
  linarith

/-- The real row-size lower bound used in weighted incidence sums. -/
theorem real_div_ten_sub_one_le {m n : ℕ} (h : m / 10 ≤ n) :
    (m : ℝ) / 10 - 1 ≤ (n : ℝ) :=
  (real_div_ten_sub_one_lt h).le

end QuantitativeVanDerWaerden

end OAI


