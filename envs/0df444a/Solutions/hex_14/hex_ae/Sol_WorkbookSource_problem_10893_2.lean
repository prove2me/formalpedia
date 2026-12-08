-- Prove2me | solution 2 for WorkbookSource.problem_10893
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T09:24:06.596013+00:00
-- url     : https://prove2.me/submissions/efa6b470-1769-4835-84e7-c63b64f5831d

import Mathlib
open Real Nat
theorem solution : 10112369 - 10113459 = -1090 := by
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
