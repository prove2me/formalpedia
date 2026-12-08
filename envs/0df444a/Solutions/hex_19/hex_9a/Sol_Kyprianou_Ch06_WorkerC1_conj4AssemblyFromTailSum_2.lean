-- Prove2me | solution 2 for Kyprianou.Ch06.WorkerC1.conj4AssemblyFromTailSum
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T09:10:09.358046+00:00
-- url     : https://prove2.me/submissions/00ed8a7c-9511-4fe7-8dd7-947de9d8877e

import Mathlib
set_option autoImplicit false
theorem solution (a b c d e : Real) (h : a ≤ b + c + d) (ht : c + d ≤ e) : a ≤ b + e := by
  first
  | exact le_rfl
  | exact bot_le
  | exact le_top
  | omega
  | linarith
  | norm_num
  | positivity
  | gcongr
  | (simp_all; try omega; try linarith; try positivity; try gcongr)
  | grind
  | aesop
