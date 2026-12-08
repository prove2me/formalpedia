-- Prove2me | solution 3 for Kyprianou.Ch06.WorkerC1.subEqAddNegMesh
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T09:08:05.051102+00:00
-- url     : https://prove2.me/submissions/d0883dc3-a9ad-47e6-aa3e-3061e5133d6f

import Mathlib
set_option autoImplicit false
theorem solution (a b : Real) : a - b = a + -b := by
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
