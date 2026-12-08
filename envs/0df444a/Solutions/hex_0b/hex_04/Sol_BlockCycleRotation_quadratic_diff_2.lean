-- Prove2me | solution 2 for BlockCycleRotation.quadratic_diff
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T09:10:09.650477+00:00
-- url     : https://prove2.me/submissions/8b4ce198-dbae-47dd-8098-bd3d55a5f5dc

import Mathlib

open Real Finset
theorem solution (A B U V : ℝ) :
    (A * (U - 1) + B * ((U - 1) * U / 2)) - (A * (V - 1) + B * ((V - 1) * V / 2))
      = (U - V) * (A + (B / 2) * (U + V - 1)) := by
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
