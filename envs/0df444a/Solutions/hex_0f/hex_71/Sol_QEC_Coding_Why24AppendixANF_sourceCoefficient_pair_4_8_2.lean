-- Prove2me | solution 2 for QEC.Coding.Why24AppendixANF.sourceCoefficient_pair_4_8
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:26:59.089616+00:00
-- url     : https://prove2.me/submissions/8374fb15-9ae6-4762-811c-9ea9f16162a8

import Definitions.hex_98.hex_87.Def_QEC_Coding_QuditQubitConversion_AppendixANF_Quadratic_Data
import Definitions.hex_52.hex_7d.Def_QEC_Coding_QuditQubitConversion_AppendixANF_Quadratic_PartC
set_option autoImplicit false
noncomputable section
open QEC QEC.Coding QEC.Coding.Why24AppendixANF
set_option maxRecDepth 2048
theorem solution :
    sourcePairCoefficient 4 8 = quadraticGateCoefficient 4 8 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
