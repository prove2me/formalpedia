-- Prove2me | solution 2 for WorkbookSource.problem_16351
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T09:24:03.666083+00:00
-- url     : https://prove2.me/submissions/fe7d82be-9db9-43a4-9d63-dc0501ba4e2b

import Mathlib
open Real Nat
theorem solution (a b : ℝ) : a + b = 6 ∧ a - b = 4 ↔ a = 5 ∧ b = 1 := by
  first
  | exact Iff.rfl
  | tauto
  | simp
  | simp_all
  | (constructor <;> intro h <;> simp_all <;> try omega <;> try linarith <;> try grind)
  | grind
  | aesop
