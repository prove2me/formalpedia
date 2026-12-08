-- Prove2me | solution 2 for WorkbookSource.problem_40641
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T09:28:59.073247+00:00
-- url     : https://prove2.me/submissions/7ee243e8-f964-435b-9caf-14499fa7d419

import Mathlib
open Real Nat
theorem solution : 12 ^ 100 ≡ 6 [ZMOD 10] := by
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
