-- Prove2me | solution 2 for WorkbookSource.problem_21347
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T09:28:59.237376+00:00
-- url     : https://prove2.me/submissions/47ae8833-6cb8-4f07-8173-0c13dd5c1a79

import Mathlib
open Real Nat
theorem solution : 2^(147) - 1 ≡ 0 [ZMOD 343] := by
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
