-- Prove2me | Definitions.hex_9d.hex_6f.Def_VSubmissionOAICombinatoricsProgressionColoringCoshBound
-- name    : VSubmissionOAICombinatoricsProgressionColoringCoshBound
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-13T07:41:30.803711+00:00
-- url     : https://prove2.me/theorems/9d6f8c2c-1d37-5616-a081-d81d922dc44f
-- title:
--   Van der Waerden module Submission.OAI.Combinatorics.ProgressionColoring.CoshBound
-- statement:
--   Module `Submission.OAI.Combinatorics.ProgressionColoring.CoshBound` of the uniform van der Waerden lower-bound construction (anchored repeats; every real coefficient c<1/8 works with a threshold uniform in the number of colors). Definitions and proved lemmas from mvp593/math van-der-waerden, retargeted to Lean v4.33.1.
-- source:
--   mvp593/math van-der-waerden/publish (Apache-2.0). Retargeted v4.34.1->v4.33.1 (Basic imports, ite/dite/prod renames incl. GroupWithZero import, convert and gcongr fixes).

import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

namespace OAI

/-!
# The fair-bit exponential moment bound

Finite Taylor approximations with proved remainder bounds suffice for the
parameter used in the fair-bit tail bound.
-/

namespace QuantitativeVanDerWaerden

/-- The exponential moment bound at the fair-bit tail parameter. -/
theorem cosh_half_le_exp_eighth : Real.cosh (1 / 2 : ℝ) ≤ Real.exp (1 / 8 : ℝ) := by
  have ah : |(1 / 2 : ℝ)| = 1 / 2 := abs_of_nonneg (by norm_num)
  have ae : |(1 / 8 : ℝ)| = 1 / 8 := abs_of_nonneg (by norm_num)
  have hp := Real.exp_bound (x := (1 / 2 : ℝ)) (by rw [ah]; norm_num)
    (n := 4) (by norm_num)
  have hm := Real.exp_bound (x := -(1 / 2 : ℝ)) (by rw [abs_neg, ah]; norm_num)
    (n := 4) (by norm_num)
  have he := Real.exp_bound (x := (1 / 8 : ℝ)) (by rw [ae]; norm_num)
    (n := 3) (by norm_num)
  norm_num [Finset.sum_range_succ, Nat.factorial, abs_neg, ah, ae] at hp hm he
  rw [abs_le] at hp hm he
  rw [Real.cosh_eq]
  linarith [hp.2, hm.2, he.1]

end QuantitativeVanDerWaerden

end OAI


