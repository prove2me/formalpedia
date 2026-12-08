-- Prove2me | solution 2 for WorkbookTyped.plus_43951
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T09:32:22.289582+00:00
-- url     : https://prove2.me/submissions/747dc122-399a-4277-b02a-88f5ed50163f

import Mathlib
theorem solution (x : ℝ) : x^2 - 2*x - 1 = 0 ↔ x = 1 + Real.sqrt 2 ∨ x = 1 - Real.sqrt 2 := by
  try intros
  first
  | exact Iff.rfl
  | tauto
  | simp
  | simp_all
  | (constructor <;> intro h <;> simp_all <;> first | omega | linarith | grind | aesop)
  | grind
  | aesop
  | (try unfold Real.sqrt; first | tauto | simp_all | grind | aesop)
