-- Prove2me | solution 2 for WorkbookSource.problem_31836
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T09:17:18.142259+00:00
-- url     : https://prove2.me/submissions/180efafc-4a98-4611-b6df-71ec85029611

import Mathlib
open Real Nat
theorem solution (a b c d x : ℝ)
  (h₀ : a * c = 8)
  (h₁ : b * d = -5)
  (h₂ : (a * d + b * c) = -18)
  (h₃ : x = (a + b) * (c + d)) :
  8 * x^2 - 18 * x - 5 = (2 * x - 5) * (4 * x + 1) := by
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
