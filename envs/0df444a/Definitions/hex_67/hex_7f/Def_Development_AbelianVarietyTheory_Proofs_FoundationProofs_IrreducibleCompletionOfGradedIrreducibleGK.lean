-- Prove2me | Definitions.hex_67.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IrreducibleCompletionOfGradedIrreducibleGK
-- name    : Development_AbelianVarietyTheory_Proofs_FoundationProofs_IrreducibleCompletionOfGradedIrreducibleGK
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-28T15:24:28.559984+00:00
-- url     : https://prove2.me/theorems/677fa4f6-8720-5977-bae5-34a2508c90ff
-- title:
--   Irreducible Completion Of Graded Irreducible GK
-- statement:
--   Definitions and structural lemmas for Irreducible Completion Of Graded Irreducible GK, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/IrreducibleCompletionOfGradedIrreducibleGK.lean

import Mathlib
import Definitions.hex_55.hex_7e.Def_Formalism_SharpRestriction_Divisibility_SchurIrreducible
import Definitions.hex_7b.hex_e8.Def_Development_AbelianVarietyTheory_BlockTheory_TorsionBlocks_HeckeCharacterParameters
import Definitions.hex_96.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SameBlockOfPosC
import Definitions.hex_d0.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_MemOfIsometryEigenOfDenseISup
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
namespace GlobalTheory
end GlobalTheory


