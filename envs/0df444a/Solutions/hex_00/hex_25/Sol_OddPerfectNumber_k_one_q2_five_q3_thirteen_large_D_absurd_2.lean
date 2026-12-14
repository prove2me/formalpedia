-- Prove2me | solution 2 for OddPerfectNumber.k_one_q2_five_q3_thirteen_large_D_absurd
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T02:53:35.162688+00:00
-- url     : https://prove2.me/submissions/18321b48-4180-404c-b53d-335f521bbf76

import Mathlib
theorem solution (D : Nat)
    (hDlow : 215 ≤ D) (hDupper : D ≤ 685)
    (h5pow : 390625 ∣ D) :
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
