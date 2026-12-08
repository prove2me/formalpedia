-- Prove2me | solution 2 for WorkbookSource.problem_13562
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T09:24:14.288038+00:00
-- url     : https://prove2.me/submissions/68d779b3-b7ea-405e-83b2-e921bb7b4a66

import Mathlib
open Real Nat
theorem solution : ∑ k ∈ Finset.range 16, choose 46 (3 * k) = 23456248059221 := by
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
