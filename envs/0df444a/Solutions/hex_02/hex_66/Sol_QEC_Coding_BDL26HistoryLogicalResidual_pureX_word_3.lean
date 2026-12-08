-- Prove2me | solution 3 for QEC.Coding.BDL26HistoryLogicalResidual.pureX_word
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T14:06:08.934762+00:00
-- url     : https://prove2.me/submissions/672de3af-2521-4623-86dd-4e05e3b6fed8

import Definitions.hex_95.hex_18.Def_QEC_Coding_FiniteAlternatingConstruction_HistoryErrorTelescoping
import Definitions.hex_37.hex_42.Def_QEC_Coding_FiniteAlternatingConstruction_LogicalQubitPreservation
import Definitions.hex_7f.hex_7c.Def_QEC_Coding_FiniteAlternatingConstruction_HistoryLogicalResidual_Intervals
set_option autoImplicit false
noncomputable section
open QEC QEC.Coding QEC.Coding.BDL26HistoryLogicalResidual
open MultiscaleDecoder BDL26HistorySyndromeSensitivity BDL26HistoryErrorTelescoping
open BDL26FiniteTannerSquare BDL26DecodingGraph BDL26IndexedDecoder
open BDL26RZMap1CoordinateBridge
open scoped Classical
variable (S : OddScale) (n : Nat)
theorem solution (r : Nat) (v : FC.Cocycle S r) : (pureX S r v).val = v.val := by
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
  | (try unfold pureX; try unfold val; try unfold v.val; first | rfl | ring | abel | norm_num | simp_all | grind)
