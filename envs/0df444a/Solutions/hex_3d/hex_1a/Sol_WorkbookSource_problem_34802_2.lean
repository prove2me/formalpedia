-- Prove2me | solution 2 for WorkbookSource.problem_34802
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T09:24:27.145969+00:00
-- url     : https://prove2.me/submissions/55f62eef-9eab-4806-8aa5-1e8a195483ca

import Mathlib
open Real Nat
theorem solution (a b c : ℝ) : (a^2 + a * b + b^2) * (a^2 + a * c + c^2) - (a^2 + a * (b + c) / 2 + b * c)^2 = 3 / 4 * a^2 * (b - c)^2 := by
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
