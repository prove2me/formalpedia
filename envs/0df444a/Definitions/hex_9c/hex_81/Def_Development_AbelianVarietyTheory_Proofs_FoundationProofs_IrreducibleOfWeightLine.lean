-- Prove2me | Definitions.hex_9c.hex_81.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IrreducibleOfWeightLine
-- name    : Development_AbelianVarietyTheory_Proofs_FoundationProofs_IrreducibleOfWeightLine
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-28T13:04:35.103259+00:00
-- url     : https://prove2.me/theorems/9c81c2ca-7281-57bc-abcb-f908f72afe59
-- title:
--   Irreducible Of Weight Line
-- statement:
--   Definitions and structural lemmas for Irreducible Of Weight Line, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/IrreducibleOfWeightLine.lean

import Mathlib
import Definitions.hex_55.hex_7e.Def_Formalism_SharpRestriction_Divisibility_SchurIrreducible
import Definitions.hex_7b.hex_e8.Def_Development_AbelianVarietyTheory_BlockTheory_TorsionBlocks_HeckeCharacterParameters
import Definitions.hex_96.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SameBlockOfPosC
import Definitions.hex_8b.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_MemISupInfWeightSubmoduleOfDiagonalStableStatement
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
namespace GlobalTheory.FockIrr
end GlobalTheory.FockIrr


