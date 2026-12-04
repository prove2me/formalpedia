-- Prove2me | solution 1 for LefebvreLemmas.ineq_nesbitt
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-04T08:40:03.936487+00:00
-- url     : https://prove2.me/submissions/2e7e6c05-fb65-4fdd-9f8d-d8451ffb8dc6

import Mathlib
set_option autoImplicit false
theorem solution (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    3 / 2 ≤ a / (b + c) + b / (c + a) + c / (a + b) := by
  field_simp (disch := positivity)
  linarith only [mul_nonneg (add_pos ha hb).le (sq_nonneg (a-b)), mul_nonneg (add_pos hb hc).le (sq_nonneg (b-c)), mul_nonneg (add_pos hc ha).le (sq_nonneg (c-a))]
