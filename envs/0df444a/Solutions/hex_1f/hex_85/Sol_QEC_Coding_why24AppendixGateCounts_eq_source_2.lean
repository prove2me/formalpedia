-- Prove2me | solution 2 for QEC.Coding.why24AppendixGateCounts_eq_source
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:15:24.520548+00:00
-- url     : https://prove2.me/submissions/728a3e7e-0b34-49aa-a6c4-020f2ccb206e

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
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
