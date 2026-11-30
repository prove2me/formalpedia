-- Prove2me | Definitions.hex_bf.hex_83.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FockTensorIntertwinerUniqueAndRangeStatement
-- name    : Development_AbelianVarietyTheory_Proofs_FoundationProofs_FockTensorIntertwinerUniqueAndRangeStatement
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-28T11:50:45.085152+00:00
-- url     : https://prove2.me/theorems/bf83fbc9-c72b-5599-a48a-77430936b258
-- title:
--   Fock Tensor Intertwiner Unique And Range Statement
-- statement:
--   Definitions and structural lemmas for Fock Tensor Intertwiner Unique And Range Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/FockTensorIntertwinerUniqueAndRangeStatement.lean

import Mathlib
import Definitions.hex_70.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FockTensorIntertwinerUniqueAndRange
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


