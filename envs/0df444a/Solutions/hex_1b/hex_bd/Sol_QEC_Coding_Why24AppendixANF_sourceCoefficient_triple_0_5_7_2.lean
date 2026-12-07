-- Prove2me | solution 2 for QEC.Coding.Why24AppendixANF.sourceCoefficient_triple_0_5_7
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:28:52.915779+00:00
-- url     : https://prove2.me/submissions/19c592a5-cef2-4230-a784-7ae2a44b5a82

import Definitions.hex_e2.hex_86.Def_QEC_Coding_QuditQubitConversion_AppendixANF_Cubic_Data
import Definitions.hex_9c.hex_24.Def_QEC_Coding_QuditQubitConversion_AppendixANF_Cubic_Part03
set_option autoImplicit false
noncomputable section
open QEC QEC.Coding QEC.Coding.Why24AppendixANF
set_option maxRecDepth 2048
theorem solution :
    sourceTripleCoefficient 0 5 7 = cubicGateCoefficient 0 5 7 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
