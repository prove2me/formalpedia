-- Prove2me | solution 2 for QEC.Distillation.assembleTagged_extractBlock
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:40:08.171823+00:00
-- url     : https://prove2.me/submissions/56865a02-f8ed-45ce-a9f1-2ce271018dca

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
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
