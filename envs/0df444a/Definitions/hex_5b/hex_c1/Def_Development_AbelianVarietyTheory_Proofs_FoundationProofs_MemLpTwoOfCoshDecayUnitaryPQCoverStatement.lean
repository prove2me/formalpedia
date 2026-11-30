-- Prove2me | Definitions.hex_5b.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_MemLpTwoOfCoshDecayUnitaryPQCoverStatement
-- name    : Development_AbelianVarietyTheory_Proofs_FoundationProofs_MemLpTwoOfCoshDecayUnitaryPQCoverStatement
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-29T02:01:16.484017+00:00
-- url     : https://prove2.me/theorems/5bc16ad1-1f97-432b-8b07-75a379d90fe1
-- title:
--   Mem Lp Two Of Cosh Decay Unitary PQCover Statement
-- statement:
--   Definitions and structural lemmas for Mem Lp Two Of Cosh Decay Unitary PQCover Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/MemLpTwoOfCoshDecayUnitaryPQCoverStatement.lean

import Mathlib
import Definitions.hex_17.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_MemLpTwoOfCoshDecayUnitaryPQCover
import Mathlib
import Definitions.hex_55.hex_7e.Def_Formalism_SharpRestriction_Divisibility_SchurIrreducible
import Definitions.hex_7b.hex_e8.Def_Development_AbelianVarietyTheory_BlockTheory_TorsionBlocks_HeckeCharacterParameters
import Definitions.hex_50.hex_80.Def_Development_AbelianVarietyTheory_BlockTheory_TorsionBlocks_CartanCoshPower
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


