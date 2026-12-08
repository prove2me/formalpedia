-- Prove2me | solution 2 for WorkbookSource.problem_25879
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T09:24:13.502826+00:00
-- url     : https://prove2.me/submissions/f6a77339-2921-48a3-93b2-fdeb9a7a9a68

import Mathlib
open Real Nat
theorem solution :
  Nat.gcd (2^20 - 1) (2^110 - 1) = 1023 := by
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
