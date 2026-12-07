-- Prove2me | solution 2 for QEC.Coding.Why24AppendixANF.sourceCoefficient_triple_0_6_7
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:28:55.634213+00:00
-- url     : https://prove2.me/submissions/14073d98-ccb0-4837-955f-b2e6ed725fbd

import Definitions.hex_e2.hex_86.Def_QEC_Coding_QuditQubitConversion_AppendixANF_Cubic_Data
import Definitions.hex_52.hex_37.Def_QEC_Coding_QuditQubitConversion_AppendixANF_Cubic_Part04
set_option autoImplicit false
noncomputable section
open QEC QEC.Coding QEC.Coding.Why24AppendixANF
set_option maxRecDepth 2048
theorem solution :
    sourceTripleCoefficient 0 6 7 = cubicGateCoefficient 0 6 7 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
