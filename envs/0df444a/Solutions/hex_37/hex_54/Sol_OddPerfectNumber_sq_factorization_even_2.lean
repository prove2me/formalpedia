-- Prove2me | solution 2 for OddPerfectNumber.sq_factorization_even
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T02:53:27.713138+00:00
-- url     : https://prove2.me/submissions/eee42531-92f1-4bc9-ae6c-d3127eba023f

import Mathlib
theorem solution (m q : Nat) :
    Even ((m ^ 2).factorization q) := by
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
