-- Prove2me | solution 1 for WorkbookSource.problem_17280
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T09:24:07.087814+00:00
-- url     : https://prove2.me/submissions/1230c217-12c2-4f32-8f32-376200e03085

import Mathlib
open Real Nat
theorem solution : choose 18 4 - choose 10 3 = 2940 := by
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
