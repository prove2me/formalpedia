-- Prove2me | solution 2 for OddPerfectNumber.four_support_scaled_abundance_contradiction
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T02:53:35.069262+00:00
-- url     : https://prove2.me/submissions/43873e4d-401e-4dcc-be1f-5c2abadac6a1

import Mathlib
theorem solution (x y : Nat)
    (hupper : 2880 * x < 5005 * y)
    (hlower : 5184 * y ≤ 2880 * x) :
    False := by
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
