-- Prove2me | solution 2 for QEC.Coding.BDL26HistoryLogicalResidual.pureX_word
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:23:36.861672+00:00
-- url     : https://prove2.me/submissions/84e094a7-55e4-4d27-8889-43f18685e3dd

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
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
