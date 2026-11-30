-- Prove2me | Definitions.hex_9e.hex_30.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_LocalPairPowerSumValue
-- name    : Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_LocalPairPowerSumValue
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-29T09:39:35.161132+00:00
-- url     : https://prove2.me/theorems/9e302af8-78bc-5c88-8222-458e4abaa2f4
-- title:
--   Local Pair Power Sum Value
-- statement:
--   Definitions and structural lemmas for Local Pair Power Sum Value, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/DivisibilityProofs/LocalPairPowerSumValue.lean

import Mathlib
import Definitions.hex_53.hex_d7.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_BundleChernComparison
import Definitions.hex_1c.hex_40.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_StatementsFlagIndependence
import Definitions.hex_cd.hex_66.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_OfSteps
import Definitions.hex_fa.hex_74.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PVerticalDivisorsCommute
import Definitions.hex_74.hex_02.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_CycNumIntAndComb
import Definitions.hex_8b.hex_e7.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_CycleNumberLinearStatement
import Definitions.hex_fc.hex_e0.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_CycleNumberMulExpandStatement
import Definitions.hex_6c.hex_47.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_CycleNumberRenameStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial GroundTheory.Heights₂.Heights.NumbersDVR GlobalTheory.CompanionTheory.Ar.Num
namespace GlobalTheory.CompanionTheory.Ar.Num
end GlobalTheory.CompanionTheory.Ar.Num


