-- Prove2me | solution 2 for QEC.Coding.f256RMFEpsi_one
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-06T11:51:39.373694+00:00
-- url     : https://prove2.me/submissions/1adf3c0d-1035-4121-a781-f9f9b9a715a4

import Definitions.hex_c6.hex_a3.Def_QEC_Coding_FiniteFieldMultiplication_MultiplicationEmbedding
import Definitions.hex_c8.hex_56.Def_QEC_Coding_FiniteFieldMultiplication_ReverseEmbedding
import Definitions.hex_e7.hex_8d.Def_QEC_Coding_FiniteFieldMultiplication_Selector
import Theorems.hex_0a.hex_fd.Thm_QEC_Coding_f256RMFEphi_apply
import Theorems.hex_91.hex_ec.Thm_QEC_Coding_f256RMFEpsi_phi


set_option autoImplicit false
open QEC QEC.Coding
namespace QEC.Coding
theorem _root_.solution : f256RMFEpsi 1 = 1 := by
  simpa [f256RMFEphi_apply] using f256RMFEpsi_phi (1 : ZMod 2)
end QEC.Coding
