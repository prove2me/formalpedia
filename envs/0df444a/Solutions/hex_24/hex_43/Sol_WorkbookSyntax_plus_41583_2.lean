-- Prove2me | solution 2 for WorkbookSyntax.plus_41583
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T09:32:22.165273+00:00
-- url     : https://prove2.me/submissions/7b2f6e58-f48d-49ba-9c6e-d485b8a2d731

import Mathlib
open Nat
theorem solution : ∑ x ∈ Finset.Icc 1 3, 2 * x = 12 := by
  try intros
  first
  | rfl
  | ring
  | abel
  | norm_num
  | simp
  | simp_all
  | (simp_all; first | ring | abel | norm_num)
  | (field_simp; first | ring | simp_all)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold Finset.Icc; first | rfl | ring | abel | norm_num | simp_all | grind)
