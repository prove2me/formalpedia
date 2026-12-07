-- Prove2me | solution 2 for QEC.Coding.Why24AppendixANF.sourceCoefficient_triple_6_8_9
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:28:41.59235+00:00
-- url     : https://prove2.me/submissions/7dad20d6-5651-4151-81c0-b4be51db051a

import Definitions.hex_e2.hex_86.Def_QEC_Coding_QuditQubitConversion_AppendixANF_Cubic_Data
import Definitions.hex_ec.hex_8b.Def_QEC_Coding_QuditQubitConversion_AppendixANF_Cubic_Part15
set_option autoImplicit false
noncomputable section
open QEC QEC.Coding QEC.Coding.Why24AppendixANF
set_option maxRecDepth 2048
theorem solution :
    sourceTripleCoefficient 6 8 9 = cubicGateCoefficient 6 8 9 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
