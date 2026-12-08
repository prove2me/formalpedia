-- Prove2me | solution 2 for TestCleanOpen2
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T09:07:12.51548+00:00
-- url     : https://prove2.me/submissions/15900a65-6c54-435a-83bb-f045a7b232c6

import Mathlib
theorem solution (n : Nat) : n + 0 = n := by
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
