-- Prove2me | solution 2 for OddPerfectNumber.q2_five_q3_twentynine_phi13_certificates
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T02:53:30.182882+00:00
-- url     : https://prove2.me/submissions/38f72969-68d8-4232-8219-5565ad4f7399

import Mathlib
theorem solution :
    2237 ∣ ∑ i ∈ Finset.range 13, 47 ^ i ∧
      79 ∣ ∑ i ∈ Finset.range 13, 89 ^ i := by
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
