-- Prove2me | solution 2 for QEC.Coding.why24AppendixReverseOutcome_card
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:20:00.620771+00:00
-- url     : https://prove2.me/submissions/55bc443d-23c4-4bb6-95b3-f410d1b27e83

import Definitions.hex_84.hex_62.Def_QEC_Coding_QuditQubitConversion_AppendixANF_Gate_Data
import Definitions.hex_7e.hex_ed.Def_QEC_Coding_QuditQubitConversion_AppendixANF_Gate_ReversePhase
set_option autoImplicit false
noncomputable section
open QEC QEC.Coding
theorem solution :
    Fintype.card Why24AppendixReverseOutcome = 128 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
