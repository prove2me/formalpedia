-- Prove2me | solution 2 for WorkbookSource.problem_40670
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T09:24:05.566722+00:00
-- url     : https://prove2.me/submissions/e2380e2f-7bcf-4918-a1e4-a0752a8e335b

import Mathlib
open Real Nat
theorem solution :
  (2^20) % 7 = 4 := by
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
