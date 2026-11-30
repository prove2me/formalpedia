-- Prove2me | Definitions.hex_48.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_InvariantInnerFormsProportionalWeightLine
-- name    : Development_AbelianVarietyTheory_Proofs_FoundationProofs_InvariantInnerFormsProportionalWeightLine
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-28T12:18:11.993815+00:00
-- url     : https://prove2.me/theorems/48a66c97-d5cb-4769-9386-dd3aee430d80
-- title:
--   Invariant Inner Forms Proportional Weight Line
-- statement:
--   Definitions and structural lemmas for Invariant Inner Forms Proportional Weight Line, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/InvariantInnerFormsProportionalWeightLine.lean

import Mathlib
import Definitions.hex_55.hex_7e.Def_Formalism_SharpRestriction_Divisibility_SchurIrreducible
import Definitions.hex_7b.hex_e8.Def_Development_AbelianVarietyTheory_BlockTheory_TorsionBlocks_HeckeCharacterParameters
import Definitions.hex_96.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SameBlockOfPosC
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
namespace GlobalTheory.FockForm
end GlobalTheory.FockForm


