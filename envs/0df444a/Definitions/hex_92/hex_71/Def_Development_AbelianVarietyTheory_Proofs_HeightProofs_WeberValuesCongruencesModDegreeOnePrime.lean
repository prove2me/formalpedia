-- Prove2me | Definitions.hex_92.hex_71.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_WeberValuesCongruencesModDegreeOnePrime
-- name    : Development_AbelianVarietyTheory_Proofs_HeightProofs_WeberValuesCongruencesModDegreeOnePrime
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-28T15:09:16.791418+00:00
-- url     : https://prove2.me/theorems/9271f8f7-1dfa-5bad-b89e-868d43c60d53
-- title:
--   Weber Values Congruences Mod Degree One Prime
-- statement:
--   Definitions and structural lemmas for Weber Values Congruences Mod Degree One Prime, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/WeberValuesCongruencesModDegreeOnePrime.lean

import Mathlib
import Definitions.hex_83.hex_74.Def_Development_AbelianVarietyTheory_Definitions_HeightFunctions_FiniteDimensionalOfSz
import Definitions.hex_65.hex_75.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_LFunctionPositiveConductorFourEight
import Definitions.hex_62.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsFieldCmCurvesUnitDiscriminant
import Definitions.hex_1e.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_WeberInvariantCongruencesImaginaryQuadratic
import Definitions.hex_1f.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_WeierstrassPMulCongrFrobeniusOfPrimeNormStatement
import Definitions.hex_e8.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_TorsionIntegralDistinctOfPosStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Polynomial GlobalTheory.FieldSize GlobalTheory.WeberCongruence
open scoped IntermediateField
namespace GlobalTheory.WeberCongruenceAnyOrder
end GlobalTheory.WeberCongruenceAnyOrder


