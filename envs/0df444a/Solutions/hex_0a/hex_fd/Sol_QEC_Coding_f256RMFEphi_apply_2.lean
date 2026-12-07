-- Prove2me | solution 2 for QEC.Coding.f256RMFEphi_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:58:43.9357+00:00
-- url     : https://prove2.me/submissions/bec3ebac-b60c-4cb5-b89f-d92a7f3fffe4

import Definitions.hex_fe.hex_f4.Def_QEC_Coding_FiniteFieldMultiplication_SelfDualBasis
import Definitions.hex_c8.hex_56.Def_QEC_Coding_FiniteFieldMultiplication_ReverseEmbedding
set_option autoImplicit false
open QEC QEC.Coding
theorem solution (bit : ZMod 2) :
    f256RMFEphi bit = algebraMap (ZMod 2) F256 bit := by 
  first | rfl | (ext; rfl) | (ext _; rfl) | (ext _ _; rfl)
