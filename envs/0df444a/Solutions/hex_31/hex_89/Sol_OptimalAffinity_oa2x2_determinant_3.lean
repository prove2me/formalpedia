-- Prove2me | solution 3 for OptimalAffinity.oa2x2_determinant
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T13:29:53.395849+00:00
-- url     : https://prove2.me/submissions/b060d529-5e5a-4985-bd74-8f92183465f0

module
public import Mathlib
public import Definitions.hex_45.hex_8b.Def_proofs_OptimalAffinity_Source
set_option autoImplicit true
@[expose] public section
public section
open OptimalAffinity
theorem solution : determinant oa2x2 = -1 := by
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
  | (try unfold determinant; try unfold oa2x2; first | rfl | ring | abel | norm_num | simp_all | grind)
