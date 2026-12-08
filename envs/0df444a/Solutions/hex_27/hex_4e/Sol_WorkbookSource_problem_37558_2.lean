-- Prove2me | solution 2 for WorkbookSource.problem_37558
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T09:24:13.593542+00:00
-- url     : https://prove2.me/submissions/c9c18597-d163-4cf3-ad4d-239b077a804a

import Mathlib
open Real Nat
theorem solution : √(2014*2015*2016*2017 + 1) = 4062239 := by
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
