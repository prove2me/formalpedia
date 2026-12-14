-- Prove2me | solution 2 for OddPerfectNumber.Kernel.dris_five_probe_layout
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T02:53:27.127135+00:00
-- url     : https://prove2.me/submissions/19537cff-030f-41cc-9082-74fe187e4e44

import Mathlib
theorem solution (a b : Nat) (h : a = b) : b = a := by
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
