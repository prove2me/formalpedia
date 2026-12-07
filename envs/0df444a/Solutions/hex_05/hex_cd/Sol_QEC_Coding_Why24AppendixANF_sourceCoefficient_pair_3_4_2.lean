-- Prove2me | solution 2 for QEC.Coding.Why24AppendixANF.sourceCoefficient_pair_3_4
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:26:59.238631+00:00
-- url     : https://prove2.me/submissions/f322d283-bb65-4589-8cf7-13f2677c3946

import Definitions.hex_98.hex_87.Def_QEC_Coding_QuditQubitConversion_AppendixANF_Quadratic_Data
import Definitions.hex_52.hex_7d.Def_QEC_Coding_QuditQubitConversion_AppendixANF_Quadratic_PartC
set_option autoImplicit false
noncomputable section
open QEC QEC.Coding QEC.Coding.Why24AppendixANF
set_option maxRecDepth 2048
theorem solution :
    sourcePairCoefficient 3 4 = quadraticGateCoefficient 3 4 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
