-- Prove2me | solution 3 for QEC.Coding.Why24AppendixANF.sourceCoefficient_triple_5_7_8
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T14:35:09.896769+00:00
-- url     : https://prove2.me/submissions/0d10249d-7709-49a3-b733-45b1d5c0f8a1

import Definitions.hex_e2.hex_86.Def_QEC_Coding_QuditQubitConversion_AppendixANF_Cubic_Data
import Definitions.hex_ec.hex_8b.Def_QEC_Coding_QuditQubitConversion_AppendixANF_Cubic_Part15
set_option autoImplicit false
noncomputable section
open QEC QEC.Coding QEC.Coding.Why24AppendixANF
set_option maxRecDepth 2048
theorem solution :
    sourceTripleCoefficient 5 7 8 = cubicGateCoefficient 5 7 8 := by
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
