-- Prove2me | solution 2 for QEC.Coding.Why24AppendixANF.sourceCoefficient_pair_4_9
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:26:58.981469+00:00
-- url     : https://prove2.me/submissions/aae2eb09-a326-4807-b9d2-bc7dffeb5a74

import Definitions.hex_98.hex_87.Def_QEC_Coding_QuditQubitConversion_AppendixANF_Quadratic_Data
import Definitions.hex_52.hex_7d.Def_QEC_Coding_QuditQubitConversion_AppendixANF_Quadratic_PartC
set_option autoImplicit false
noncomputable section
open QEC QEC.Coding QEC.Coding.Why24AppendixANF
set_option maxRecDepth 2048
theorem solution :
    sourcePairCoefficient 4 9 = quadraticGateCoefficient 4 9 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
