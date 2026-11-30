-- Prove2me | Definitions.hex_97.hex_07.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsEquivariantTensorMapOfCyclicCommutingStatement
-- name    : Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsEquivariantTensorMapOfCyclicCommutingStatement
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-28T12:46:32.338222+00:00
-- url     : https://prove2.me/theorems/970765bc-7fac-50dd-8076-d011354b9e78
-- title:
--   Exists Equivariant Tensor Map Of Cyclic Commuting Statement
-- statement:
--   Definitions and structural lemmas for Exists Equivariant Tensor Map Of Cyclic Commuting Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsEquivariantTensorMapOfCyclicCommutingStatement.lean

import Mathlib
import Definitions.hex_1d.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsEquivariantTensorMapOfCyclicCommuting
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


