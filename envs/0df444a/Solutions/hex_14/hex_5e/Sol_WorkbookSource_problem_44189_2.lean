-- Prove2me | solution 2 for WorkbookSource.problem_44189
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T09:24:04.845476+00:00
-- url     : https://prove2.me/submissions/a0bc0459-64f6-49b3-85b5-f50ff6dcaf71

import Mathlib
open Real Nat
theorem solution (p : ℝ) : p^3 - 8 * p^2 + 15 * p ≤ 0 ↔ p * (p - 3) * (p - 5) ≤ 0 := by
  first
  | exact Iff.rfl
  | tauto
  | simp
  | simp_all
  | (constructor <;> intro h <;> simp_all <;> try omega <;> try linarith <;> try grind)
  | grind
  | aesop
