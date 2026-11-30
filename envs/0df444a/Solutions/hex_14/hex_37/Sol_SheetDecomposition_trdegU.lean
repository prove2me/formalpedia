-- Prove2me | solution 1 for SheetDecomposition.trdegU
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T17:56:01.863126+00:00
-- url     : https://prove2.me/submissions/e88ffb1c-d3ff-4ca3-9ca2-d9a0afb1c4e9

import Definitions.hex_a2.hex_35.Def_Development_WeilBound_CoreStatements_VolumeEquality_DegPushFibA
import Definitions.hex_18.hex_20.Def_GroundTheory_HeightsAndTheta_Heights_FieldsOfNumbers_PIntNumSymm
import Definitions.hex_9e.hex_20.Def_Development_WeilBound_CoreStatements_VolumeEquality_DegPushFib
import Theorems.hex_5e.hex_1b.Thm_SheetDecomposition_Fib_entPair_bij
import Theorems.hex_f4.hex_c9.Thm_SheetDecomposition_Fib_trdeg_eq


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open SheetDecomposition
open Fib
namespace SheetDecomposition
theorem _root_.solution : TrdegU := by
  intro Ψ _ p q k _ Ω _ _ u d h
  rw [trdeg_eq u h, Nat.card_eq_of_bijective _ entPair_bij, Nat.card_eq_fintype_card]
end SheetDecomposition
