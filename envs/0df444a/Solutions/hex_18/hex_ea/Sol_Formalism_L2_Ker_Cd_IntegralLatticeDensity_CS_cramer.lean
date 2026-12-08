-- Prove2me | solution 1 for Formalism.L2.Ker.Cd.IntegralLatticeDensity.CS.cramer
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-08T17:47:53.584344+00:00
-- url     : https://prove2.me/submissions/98b45115-9717-4705-b091-230caf41e181

import Mathlib.Data.Complex.Basic
import Mathlib.Tactic.Ring

set_option autoImplicit false
set_option relaxedAutoImplicit false

theorem solution (x w1 w2 : ℂ) :
    x * ((starRingEnd ℂ w1 * w2).im : ℂ) =
      ((x * starRingEnd ℂ w1).im : ℂ) * w2 - ((x * starRingEnd ℂ w2).im : ℂ) * w1 := by
  apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im] <;> ring
