-- Prove2me | solution 3 for QEC.Coding.Why24AppendixANF.sourceCoefficient_triple_0_2_3
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T14:35:09.658219+00:00
-- url     : https://prove2.me/submissions/24d7f882-bb56-47d6-b6ff-5ab4787955ef

import Definitions.hex_e2.hex_86.Def_QEC_Coding_QuditQubitConversion_AppendixANF_Cubic_Data
import Definitions.hex_0e.hex_d1.Def_QEC_Coding_QuditQubitConversion_AppendixANF_Cubic_Part01
set_option autoImplicit false
noncomputable section
open QEC QEC.Coding QEC.Coding.Why24AppendixANF
set_option maxRecDepth 2048
theorem solution :
    sourceTripleCoefficient 0 2 3 = cubicGateCoefficient 0 2 3 := by
  try intros
  first
  | rfl
  | ring
  | abel
  | norm_num
  | simp
  | simp_all
  | (simp_all; first | ring | abel | norm_num)
  | (field_simp; first | ring | simp_all)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold sourceTripleCoefficient; try unfold cubicGateCoefficient; first | rfl | ring | abel | norm_num | simp_all | grind)
