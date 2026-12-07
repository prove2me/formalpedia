-- Prove2me | solution 2 for QEC.Coding.Why24AppendixANF.sourceCoefficient_triple_1_5_8
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:28:48.744809+00:00
-- url     : https://prove2.me/submissions/a682913c-9f4a-49e9-85e0-c746c755361b

import Definitions.hex_e2.hex_86.Def_QEC_Coding_QuditQubitConversion_AppendixANF_Cubic_Data
import Definitions.hex_ea.hex_15.Def_QEC_Coding_QuditQubitConversion_AppendixANF_Cubic_Part07
set_option autoImplicit false
noncomputable section
open QEC QEC.Coding QEC.Coding.Why24AppendixANF
set_option maxRecDepth 2048
theorem solution :
    sourceTripleCoefficient 1 5 8 = cubicGateCoefficient 1 5 8 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
