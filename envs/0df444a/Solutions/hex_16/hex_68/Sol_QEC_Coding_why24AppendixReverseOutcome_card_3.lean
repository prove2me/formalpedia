-- Prove2me | solution 3 for QEC.Coding.why24AppendixReverseOutcome_card
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T13:22:41.302863+00:00
-- url     : https://prove2.me/submissions/cccd7f28-bc48-4849-9747-d9186bf38935

import Definitions.hex_84.hex_62.Def_QEC_Coding_QuditQubitConversion_AppendixANF_Gate_Data
import Definitions.hex_7e.hex_ed.Def_QEC_Coding_QuditQubitConversion_AppendixANF_Gate_ReversePhase
set_option autoImplicit false
noncomputable section
open QEC QEC.Coding
theorem solution :
    Fintype.card Why24AppendixReverseOutcome = 128 := by
  try intros
  first
  | rfl
  | omega
  | ring
  | norm_num
  | decide
  | simp
  | simp_all
  | (norm_cast; first | omega | ring | simp_all)
  | (simp_all; first | omega | ring | norm_num)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold Fintype.card; try unfold Why24AppendixReverseOutcome; first | rfl | omega | ring | norm_num | simp_all | grind)
