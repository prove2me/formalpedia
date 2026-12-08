-- Prove2me | solution 3 for QEC.Distillation.assembleTagged_extractBlock
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T15:32:35.005075+00:00
-- url     : https://prove2.me/submissions/358e3f7a-f09d-42c9-952c-1af945dba2d0

import Definitions.hex_6d.hex_0b.Def_QEC_Semantics_Core_Definitions
import Definitions.hex_89.hex_be.Def_QEC_Distillation_MultiplicativeQuditProtocol_Register
set_option autoImplicit false
noncomputable section
open QEC QEC.Distillation
universe u
variable {F ι : Type u} [Field F] [Fintype F]
omit [Field F] [Fintype F]
theorem solution (label : TaggedThreeCopyRegisterLabel F ι) :
    assembleTagged (extractBlock label) = label := by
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
  | (try unfold assembleTagged; try unfold extractBlock; try unfold label; first | rfl | ring | abel | norm_num | simp_all | grind)
