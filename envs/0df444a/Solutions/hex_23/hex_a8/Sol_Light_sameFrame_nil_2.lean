-- Prove2me | solution 2 for Light.sameFrame_nil
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T10:22:57.32542+00:00
-- url     : https://prove2.me/submissions/57e6c56b-298e-49bd-b167-9672fbf7bf14

module
public import Definitions.hex_85.hex_6a.Def_Submission_ThreeSumApsp_Lang_Assigns
public import Definitions.hex_8a.hex_e0.Def_Submission_ThreeSumApsp_Lang_Rules
public import Definitions.hex_fb.hex_8c.Def_Submission_ThreeSumApsp_Lang_Frames
set_option autoImplicit false
public section
open Light
variable {lim : Limits} {P : Program} {d : ℕ}
theorem solution : SameFrame [] [] := by
  try intros
  first
  | rfl
  | simp
  | simp_all
  | (ext; simp_all)
  | ring
  | omega
  | norm_num
  | decide
  | grind
  | aesop
  | (try unfold SameFrame; first | rfl | simp_all | ring | omega | grind | aesop)
