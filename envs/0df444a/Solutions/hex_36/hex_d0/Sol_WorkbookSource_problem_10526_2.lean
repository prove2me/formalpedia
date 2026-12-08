-- Prove2me | solution 2 for WorkbookSource.problem_10526
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T09:27:28.048996+00:00
-- url     : https://prove2.me/submissions/682bc31f-9469-4b0e-b94c-7a3e1091f71b

import Mathlib
open Real Nat
theorem solution (a b : ℝ)
  (h₀ : a ≠ 0)
  (h₁ : b ≠ 0)
  (h₂ : a ≠ b) :
  (a⁻¹ * b⁻¹) / (a⁻¹ ^ 3 - b⁻¹ ^ 3) = 1 / ((1 / a^3) - (1 / b^3)) * (1 / (a * b)) := by
  first
  | rfl
  | ring
  | abel
  | norm_num
  | simp
  | simp_all
  | (simp_all; try ring; try abel)
  | (field_simp; ring)
  | (ext; simp)
  | grind
  | aesop
