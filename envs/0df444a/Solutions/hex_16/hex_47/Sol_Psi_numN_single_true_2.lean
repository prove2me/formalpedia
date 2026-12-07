-- Prove2me | solution 2 for Psi.numN_single_true
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:08:53.257894+00:00
-- url     : https://prove2.me/submissions/95a1f39c-109f-4435-a890-54fea93d68e3

import Definitions.hex_57.hex_ca.Def_RequestProject_Psi_PathLemmas
import Definitions.hex_14.hex_35.Def_RequestProject_Psi_PhiBasic
set_option autoImplicit true
open Psi
theorem solution : numN [true] = 1 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
