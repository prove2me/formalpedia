-- Prove2me | solution 2 for QEC.Locality.word_neg_eq_self
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T08:58:50.951193+00:00
-- url     : https://prove2.me/submissions/6a641828-9ae0-46d9-baad-fcc6829feaba

import Definitions.hex_9f.hex_b8.Def_QEC_Semantics_Core_Subsystem
import Definitions.hex_f9.hex_59.Def_QEC_Coding_Stabilizer_PauliSemantics
import Definitions.hex_2d.hex_fd.Def_QEC_Locality_CorrectableRegions_LocalPauliErasureTransfer
set_option autoImplicit false
open QEC QEC.Locality
open scoped TensorProduct BigOperators
open QEC Semantics
open Coding
universe u v
variable {ι : Type u} [Fintype ι] [DecidableEq ι]
theorem solution {α : Type u} [Fintype α]
    (x : Coding.Word (ZMod 2) α) : -x = x := by 
  first | rfl | exact bot_le | exact le_top | exact le_rfl | (ext; simp) | simp | ring | omega
