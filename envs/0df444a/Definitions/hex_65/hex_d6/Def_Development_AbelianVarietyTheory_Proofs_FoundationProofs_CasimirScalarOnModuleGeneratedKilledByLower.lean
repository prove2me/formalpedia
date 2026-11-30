-- Prove2me | Definitions.hex_65.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CasimirScalarOnModuleGeneratedKilledByLower
-- name    : Development_AbelianVarietyTheory_Proofs_FoundationProofs_CasimirScalarOnModuleGeneratedKilledByLower
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-28T13:19:04.994732+00:00
-- url     : https://prove2.me/theorems/65d6c1de-3a97-5dbf-9725-bf0f8a4a6fce
-- title:
--   Casimir Scalar On Module Generated Killed By Lower
-- statement:
--   Definitions and structural lemmas for Casimir Scalar On Module Generated Killed By Lower, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/CasimirScalarOnModuleGeneratedKilledByLower.lean

import Mathlib
import Definitions.hex_55.hex_7e.Def_Formalism_SharpRestriction_Divisibility_SchurIrreducible
import Definitions.hex_7b.hex_e8.Def_Development_AbelianVarietyTheory_BlockTheory_TorsionBlocks_HeckeCharacterParameters
import Definitions.hex_96.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SameBlockOfPosC
import Definitions.hex_d4.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CasimirCentralAndOnHighestWeight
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
namespace GlobalTheory.CasimirLowest
open GlobalTheory.CasimirHighest
end GlobalTheory.CasimirLowest


