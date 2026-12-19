-- Prove2me | Definitions.hex_c7.hex_09.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GaloisActionUpperTriangularHeckeReindexOnB
-- name    : Development_AbelianVarietyTheory_Proofs_FoundationProofs_GaloisActionUpperTriangularHeckeReindexOnB
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-18T13:09:54.057254+00:00
-- url     : https://prove2.me/theorems/c709874d-e2be-5105-b9b3-44f9150b7ae9
-- title:
--   Galois Action Upper Triangular Hecke Reindex On B
-- statement:
--   Definitions and structural lemmas for Galois Action Upper Triangular Hecke Reindex On B, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/GaloisActionUpperTriangularHeckeReindexOnB.lean

import Mathlib
import Definitions.hex_2f.hex_a0.Def_Development_AbelianVarietyTheory_Definitions_Foundations_EigenOfTwoStep
import Definitions.hex_68.hex_56.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SlMulToRingEquiv
import Definitions.hex_ec.hex_76.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GalBMemKummerInvariantSetStatement
import Definitions.hex_2e.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HahnSeriesCoeffRingHomMapCoeff
import Definitions.hex_e2.hex_85.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsEqExpOfRat
import Definitions.hex_98.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExpUpperInt
import Definitions.hex_25.hex_68.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_TowerPadicCompletionMapEvalDependsOnLevelStatement
import Definitions.hex_8d.hex_54.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_BettiFunctionSubMemOfColumnsCongrStatement
import Definitions.hex_6f.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsIntExponentCongrCyclotomicCharacterStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped MatrixGroups TensorProduct
open Matrix GlobalTheory.KZ
namespace GlobalTheory.KZ.GalUpper
variable {Ω : Type} [Field Ω] [Algebra ℚ Ω] [IsAlgClosure ℚ Ω]
end GlobalTheory.KZ.GalUpper


