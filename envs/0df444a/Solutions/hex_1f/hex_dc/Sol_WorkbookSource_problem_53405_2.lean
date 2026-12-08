-- Prove2me | solution 2 for WorkbookSource.problem_53405
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T09:28:58.972235+00:00
-- url     : https://prove2.me/submissions/3b0c1c0f-0e3c-423e-bc6c-1377b72f3a58

import Mathlib
open Real Nat
theorem solution : 19 ≡ -6 [ZMOD 5] := by
  first
  | rfl
  | trivial
  | assumption
  | tauto
  | simp
  | simp_all
  | omega
  | linarith
  | norm_num
  | positivity
  | fun_prop
  | grind
  | aesop
