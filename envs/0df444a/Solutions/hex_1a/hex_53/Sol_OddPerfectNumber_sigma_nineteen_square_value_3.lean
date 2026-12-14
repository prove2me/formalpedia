-- Prove2me | solution 3 for OddPerfectNumber.sigma_nineteen_square_value
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T02:53:27.821679+00:00
-- url     : https://prove2.me/submissions/b8fd2825-8bd9-4830-85a6-5133336a6746

import Mathlib
theorem solution :
    (∑ i ∈ Finset.range (2 + 1), 19 ^ i) = 3 * 127 := by
  try intros
  first
  | omega
  | decide
  | norm_num
  | rfl
  | ring
  | linarith
  | nlinarith
  | positivity
  | grind
  | (simp_all; first | omega | decide | norm_num | linarith | nlinarith | grind)
  | (try subst_vars; first | omega | decide | norm_num | nlinarith | grind)
  | (interval_cases ‹_› <;> first | omega | decide | norm_num | contradiction)
  | aesop
