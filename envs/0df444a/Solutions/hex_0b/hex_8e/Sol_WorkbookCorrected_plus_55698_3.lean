-- Prove2me | solution 3 for WorkbookCorrected.plus_55698
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T09:08:02.995496+00:00
-- url     : https://prove2.me/submissions/633f65b6-163c-41ea-9943-8edd7bbb1467

import Mathlib
theorem solution : Nat.choose (24 - 4) 5 = 15504 := by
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
