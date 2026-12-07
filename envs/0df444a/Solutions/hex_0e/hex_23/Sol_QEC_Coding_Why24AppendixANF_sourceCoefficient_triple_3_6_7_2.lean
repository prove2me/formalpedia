-- Prove2me | solution 2 for QEC.Coding.Why24AppendixANF.sourceCoefficient_triple_3_6_7
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:28:45.309483+00:00
-- url     : https://prove2.me/submissions/0a7dc093-63d5-4e57-9916-57f8fdae613a

import Definitions.hex_e2.hex_86.Def_QEC_Coding_QuditQubitConversion_AppendixANF_Cubic_Data
import Definitions.hex_d0.hex_84.Def_QEC_Coding_QuditQubitConversion_AppendixANF_Cubic_Part13
set_option autoImplicit false
noncomputable section
open QEC QEC.Coding QEC.Coding.Why24AppendixANF
set_option maxRecDepth 2048
theorem solution :
    sourceTripleCoefficient 3 6 7 = cubicGateCoefficient 3 6 7 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
