-- Prove2me | solution 2 for QEC.Coding.Why24AppendixANF.sourceCoefficient_triple_1_4_6
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:28:49.230906+00:00
-- url     : https://prove2.me/submissions/80772a6b-6b00-4b42-b99b-3f7805bec922

import Definitions.hex_e2.hex_86.Def_QEC_Coding_QuditQubitConversion_AppendixANF_Cubic_Data
import Definitions.hex_ea.hex_15.Def_QEC_Coding_QuditQubitConversion_AppendixANF_Cubic_Part07
set_option autoImplicit false
noncomputable section
open QEC QEC.Coding QEC.Coding.Why24AppendixANF
set_option maxRecDepth 2048
theorem solution :
    sourceTripleCoefficient 1 4 6 = cubicGateCoefficient 1 4 6 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
