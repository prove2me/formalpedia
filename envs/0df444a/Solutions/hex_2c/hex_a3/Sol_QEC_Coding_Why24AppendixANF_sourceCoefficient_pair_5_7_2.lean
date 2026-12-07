-- Prove2me | solution 2 for QEC.Coding.Why24AppendixANF.sourceCoefficient_pair_5_7
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:26:58.764783+00:00
-- url     : https://prove2.me/submissions/5b7ad5e2-fff9-4bb3-bcc3-c0ecdbcd968f

import Definitions.hex_98.hex_87.Def_QEC_Coding_QuditQubitConversion_AppendixANF_Quadratic_Data
import Definitions.hex_8b.hex_b1.Def_QEC_Coding_QuditQubitConversion_AppendixANF_Quadratic_PartD
set_option autoImplicit false
noncomputable section
open QEC QEC.Coding QEC.Coding.Why24AppendixANF
set_option maxRecDepth 2048
theorem solution :
    sourcePairCoefficient 5 7 = quadraticGateCoefficient 5 7 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
