-- Prove2me | solution 3 for OddPerfectNumber.Kernel.quarter_not_dvd_three_of_five_mod_forty_eight
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T02:53:29.244041+00:00
-- url     : https://prove2.me/submissions/ec56cf99-a5a2-4061-8619-1409ee268e57

import Mathlib
theorem solution (p : Nat)
    (h48 : p % 48 = 5) :
    Not (Dvd.dvd 3 ((p - 1) / 4)) := by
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
