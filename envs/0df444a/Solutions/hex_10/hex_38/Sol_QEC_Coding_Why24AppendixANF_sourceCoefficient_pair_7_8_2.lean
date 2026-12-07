-- Prove2me | solution 2 for QEC.Coding.Why24AppendixANF.sourceCoefficient_pair_7_8
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:26:57.616864+00:00
-- url     : https://prove2.me/submissions/bd3044d6-f77b-4e83-a53d-501370f81b8e

import Definitions.hex_98.hex_87.Def_QEC_Coding_QuditQubitConversion_AppendixANF_Quadratic_Data
import Definitions.hex_8b.hex_b1.Def_QEC_Coding_QuditQubitConversion_AppendixANF_Quadratic_PartD
set_option autoImplicit false
noncomputable section
open QEC QEC.Coding QEC.Coding.Why24AppendixANF
set_option maxRecDepth 2048
theorem solution :
    sourcePairCoefficient 7 8 = quadraticGateCoefficient 7 8 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
