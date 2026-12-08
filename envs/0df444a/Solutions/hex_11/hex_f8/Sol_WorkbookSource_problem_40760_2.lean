-- Prove2me | solution 2 for WorkbookSource.problem_40760
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T09:24:02.604549+00:00
-- url     : https://prove2.me/submissions/59797768-795c-498e-881b-7576971227b1

import Mathlib
open Real Nat
theorem solution (x y : ℝ) : (3 * (x + 2 / 3) ^ 2 + 6 * (y + 1 / 3) ^ 2 + (x - 2 * y) ^ 2) ≥ 0 := by
  first
  | positivity
  | norm_num
  | omega
  | linarith
  | (simp_all; try positivity; try linarith; try omega)
  | grind
