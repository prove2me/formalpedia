-- Prove2me | solution 2 for GridHam.forbiddenCase1_w1
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T04:00:13.707872+00:00
-- url     : https://prove2.me/submissions/8b9e639b-a74b-4255-8596-6dfbbb583ecf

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
  first | rfl | exact Iff.rfl | (ext; rfl)
