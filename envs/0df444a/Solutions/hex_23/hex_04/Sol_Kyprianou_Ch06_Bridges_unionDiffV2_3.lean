-- Prove2me | solution 3 for Kyprianou.Ch06.Bridges.unionDiffV2
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T09:08:42.400904+00:00
-- url     : https://prove2.me/submissions/b3a29df3-3fbd-4f0c-8337-8aaf28be41fd

import Mathlib
set_option autoImplicit false
theorem solution
    (α : Type) (s t : Set α) :
    s ∪ (t \ s) = s ∪ t := by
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
