-- Prove2me | Definitions.hex_6c.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_NcardPrimesEqFinrankOfFrobeniusFixes
-- name    : Development_AbelianVarietyTheory_Proofs_HeightProofs_NcardPrimesEqFinrankOfFrobeniusFixes
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-28T11:28:39.188176+00:00
-- url     : https://prove2.me/theorems/6c0aaf04-2959-4875-82a1-a15e7254a311
-- title:
--   Ncard Primes Eq Finrank Of Frobenius Fixes
-- statement:
--   Definitions and structural lemmas for Ncard Primes Eq Finrank Of Frobenius Fixes, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/NcardPrimesEqFinrankOfFrobeniusFixes.lean

import Mathlib
import Definitions.hex_83.hex_74.Def_Development_AbelianVarietyTheory_Definitions_HeightFunctions_FiniteDimensionalOfSz
import Definitions.hex_65.hex_75.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_LFunctionPositiveConductorFourEight
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Polynomial GlobalTheory.FieldSize
open scoped IntermediateField
open scoped Pointwise
namespace GlobalTheory.SplitCriterion
variable {K N : Type} [Field K] [NumberField K] [Field N] [NumberField N] [Algebra K N] [IsGalois K N]
end GlobalTheory.SplitCriterion


