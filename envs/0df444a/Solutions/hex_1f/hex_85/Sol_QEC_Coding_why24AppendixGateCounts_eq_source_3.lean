-- Prove2me | solution 3 for QEC.Coding.why24AppendixGateCounts_eq_source
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T13:46:23.242332+00:00
-- url     : https://prove2.me/submissions/50933bed-c117-498d-91e3-91dd26cf82a3

import Definitions.hex_8c.hex_a7.Def_QEC_Coding_QuditQubitConversion_AppendixANF_Evaluation
import Definitions.hex_fe.hex_c0.Def_QEC_Coding_QuditQubitConversion_AppendixANF_Gate_Certificate
import Definitions.hex_84.hex_62.Def_QEC_Coding_QuditQubitConversion_AppendixANF_Gate_Data
set_option autoImplicit false
noncomputable section
open QEC QEC.Coding
open scoped BigOperators
open Why24BooleanANF
open Why24AppendixANF
theorem solution :
    why24AppendixGateCounts = (10, 20, 70) := by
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
  | (try unfold why24AppendixGateCounts; first | rfl | ring | abel | norm_num | simp_all | grind)
