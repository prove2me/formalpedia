-- Prove2me | solution 3 for QEC.Coding.Why24AppendixANF.sourceCoefficient_triple_1_5_6
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T14:35:26.872565+00:00
-- url     : https://prove2.me/submissions/d151e9da-85ae-42b3-85cd-273384a5d91e

import Definitions.hex_e2.hex_86.Def_QEC_Coding_QuditQubitConversion_AppendixANF_Cubic_Data
import Definitions.hex_ea.hex_15.Def_QEC_Coding_QuditQubitConversion_AppendixANF_Cubic_Part07
set_option autoImplicit false
noncomputable section
open QEC QEC.Coding QEC.Coding.Why24AppendixANF
set_option maxRecDepth 2048
theorem solution :
    sourceTripleCoefficient 1 5 6 = cubicGateCoefficient 1 5 6 := by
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
