-- Prove2me | solution 2 for WorkbookSource.problem_43899
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T09:28:59.467677+00:00
-- url     : https://prove2.me/submissions/241da6ba-3875-4a79-8774-8ff31e9f7ecb

import Mathlib
open Real Nat
theorem solution (p q r : Prop) : ((p ∨ q) ∧ (p → r) ∧ (q → r)) → r := by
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
