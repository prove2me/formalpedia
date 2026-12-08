-- Prove2me | solution 3 for GridHam.forbiddenCase1_w1
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T18:03:33.330946+00:00
-- url     : https://prove2.me/submissions/5dcc0971-9659-4601-82b2-7e31345c5bb3

module
public import Definitions.hex_58.hex_14.Def_GridHam_Coloring
public import Definitions.hex_86.hex_75.Def_GridHam_Forbidden
set_option autoImplicit true
@[expose] public section
public section
open GridHam
theorem solution (height : ℕ) (s t : Coord) :
    ForbiddenCase1 1 height s t ↔
      ¬ ((s = (0, 0) ∧ t = (0, height - 1)) ∨ (s = (0, height - 1) ∧ t = (0, 0))) := by
  try intros
  first
  | rfl
  | omega
  | ring
  | norm_num
  | decide
  | simp
  | simp_all
  | (norm_cast; first | omega | ring | simp_all)
  | (simp_all; first | omega | ring | norm_num)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold ForbiddenCase1; first | rfl | omega | ring | norm_num | simp_all | grind)
