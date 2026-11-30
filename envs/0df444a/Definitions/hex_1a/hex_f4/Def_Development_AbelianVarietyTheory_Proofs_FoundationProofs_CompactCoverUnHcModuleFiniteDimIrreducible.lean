-- Prove2me | Definitions.hex_1a.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CompactCoverUnHcModuleFiniteDimIrreducible
-- name    : Development_AbelianVarietyTheory_Proofs_FoundationProofs_CompactCoverUnHcModuleFiniteDimIrreducible
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-28T12:43:17.159992+00:00
-- url     : https://prove2.me/theorems/1af4e0e9-531f-5990-8a2e-d786d3a45252
-- title:
--   Compact Cover Un Hc Module Finite Dim Irreducible
-- statement:
--   Definitions and structural lemmas for Compact Cover Un Hc Module Finite Dim Irreducible, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/CompactCoverUnHcModuleFiniteDimIrreducible.lean

import Mathlib
import Definitions.hex_55.hex_7e.Def_Formalism_SharpRestriction_Divisibility_SchurIrreducible
import Definitions.hex_7b.hex_e8.Def_Development_AbelianVarietyTheory_BlockTheory_TorsionBlocks_HeckeCharacterParameters
import Definitions.hex_96.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SameBlockOfPosC
import Definitions.hex_4d.hex_50.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_DoubleCoverUpqKsetGeneratedByExp
import Definitions.hex_90.hex_10.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_IsKStableOnOfLieStableFiniteDim
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions.TH GlobalTheory.FockAlg GlobalTheory.IndefiniteRowSideFullHecke.MatrixMinorProducts MeasureTheory
open Formalism.MainNotions.SchurIrreducible (IrrU IrrGK IsHCMod)
open scoped TensorProduct
namespace GlobalTheory.CompactCoverIrr
end GlobalTheory.CompactCoverIrr


