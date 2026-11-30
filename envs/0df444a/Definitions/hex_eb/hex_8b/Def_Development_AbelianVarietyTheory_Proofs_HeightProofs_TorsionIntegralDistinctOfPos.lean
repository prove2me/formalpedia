-- Prove2me | Definitions.hex_eb.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_TorsionIntegralDistinctOfPos
-- name    : Development_AbelianVarietyTheory_Proofs_HeightProofs_TorsionIntegralDistinctOfPos
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-28T14:09:41.776367+00:00
-- url     : https://prove2.me/theorems/eb8bbb00-4f21-5981-81a6-d6ba031b7691
-- title:
--   Torsion Integral Distinct Of Pos
-- statement:
--   Definitions and structural lemmas for Torsion Integral Distinct Of Pos, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/TorsionIntegralDistinctOfPos.lean

import Mathlib
import Definitions.hex_83.hex_74.Def_Development_AbelianVarietyTheory_Definitions_HeightFunctions_FiniteDimensionalOfSz
import Definitions.hex_65.hex_75.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_LFunctionPositiveConductorFourEight
import Definitions.hex_88.hex_65.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_WeierstrassPTorsionIntegralAndDistinctMod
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
namespace GlobalTheory.TorsionIntegralPos
open GlobalTheory.TorsionIntegral
end GlobalTheory.TorsionIntegralPos


