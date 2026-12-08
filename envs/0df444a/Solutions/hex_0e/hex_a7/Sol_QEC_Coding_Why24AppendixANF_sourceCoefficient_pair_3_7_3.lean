-- Prove2me | solution 3 for QEC.Coding.Why24AppendixANF.sourceCoefficient_pair_3_7
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T14:35:31.468998+00:00
-- url     : https://prove2.me/submissions/1692141c-0df0-4209-b0af-3163e074bd9a

import Definitions.hex_98.hex_87.Def_QEC_Coding_QuditQubitConversion_AppendixANF_Quadratic_Data
import Definitions.hex_52.hex_7d.Def_QEC_Coding_QuditQubitConversion_AppendixANF_Quadratic_PartC
set_option autoImplicit false
noncomputable section
open QEC QEC.Coding QEC.Coding.Why24AppendixANF
set_option maxRecDepth 2048
theorem solution :
    sourcePairCoefficient 3 7 = quadraticGateCoefficient 3 7 := by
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
  | (try unfold sourcePairCoefficient; try unfold quadraticGateCoefficient; first | rfl | ring | abel | norm_num | simp_all | grind)
