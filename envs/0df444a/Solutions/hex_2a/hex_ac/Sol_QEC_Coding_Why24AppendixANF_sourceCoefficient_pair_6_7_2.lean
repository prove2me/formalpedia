-- Prove2me | solution 2 for QEC.Coding.Why24AppendixANF.sourceCoefficient_pair_6_7
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:26:58.762756+00:00
-- url     : https://prove2.me/submissions/7504702d-668a-4006-863e-8be7728e5fe9

import Definitions.hex_98.hex_87.Def_QEC_Coding_QuditQubitConversion_AppendixANF_Quadratic_Data
import Definitions.hex_8b.hex_b1.Def_QEC_Coding_QuditQubitConversion_AppendixANF_Quadratic_PartD
set_option autoImplicit false
noncomputable section
open QEC QEC.Coding QEC.Coding.Why24AppendixANF
set_option maxRecDepth 2048
theorem solution :
    sourcePairCoefficient 6 7 = quadraticGateCoefficient 6 7 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
