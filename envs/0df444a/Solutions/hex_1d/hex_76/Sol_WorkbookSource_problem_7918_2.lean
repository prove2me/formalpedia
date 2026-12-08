-- Prove2me | solution 2 for WorkbookSource.problem_7918
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T09:24:07.086515+00:00
-- url     : https://prove2.me/submissions/925b3b07-e1a5-4d74-976b-df2dd9022748

import Mathlib
open Real Nat
theorem solution :
  1 + 56 + 111 + 166 + 221 = 555 := by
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
