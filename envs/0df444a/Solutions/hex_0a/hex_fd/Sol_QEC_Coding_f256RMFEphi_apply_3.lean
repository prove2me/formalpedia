-- Prove2me | solution 3 for QEC.Coding.f256RMFEphi_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T10:07:19.342721+00:00
-- url     : https://prove2.me/submissions/fba74390-6f1c-4c0e-b11f-06eebdbea908

import Definitions.hex_fe.hex_f4.Def_QEC_Coding_FiniteFieldMultiplication_SelfDualBasis
import Definitions.hex_c8.hex_56.Def_QEC_Coding_FiniteFieldMultiplication_ReverseEmbedding
set_option autoImplicit false
open QEC QEC.Coding
theorem solution (bit : ZMod 2) :
    f256RMFEphi bit = algebraMap (ZMod 2) F256 bit := by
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
  | (try unfold f256RMFEphi; try unfold bit; try unfold algebraMap; first | rfl | simp_all | ring | omega | grind | aesop)
