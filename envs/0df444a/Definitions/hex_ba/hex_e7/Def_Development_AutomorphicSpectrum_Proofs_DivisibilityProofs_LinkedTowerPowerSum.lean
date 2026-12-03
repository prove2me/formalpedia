-- Prove2me | Definitions.hex_ba.hex_e7.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_LinkedTowerPowerSum
-- name    : Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_LinkedTowerPowerSum
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-03T07:00:14.055392+00:00
-- url     : https://prove2.me/theorems/bae73f28-a033-5e74-8f8e-918fbf5e4328
-- title:
--   Linked Tower Power Sum
-- statement:
--   Definitions and structural lemmas for Linked Tower Power Sum, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/DivisibilityProofs/LinkedTowerPowerSum.lean

import Mathlib
import Definitions.hex_78.hex_97.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_LocalAtPlaces
import Definitions.hex_1c.hex_40.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_StatementsFlagIndependence
import Definitions.hex_9f.hex_39.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_LogMulDegFlBracketMul
import Definitions.hex_cf.hex_d2.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_PowerSumHeightChangeModelStatement
import Definitions.hex_19.hex_02.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_LimitHeightConstantShiftStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial GroundTheory.Heights₂.Heights.NumbersDVR GlobalTheory.CompanionTheory.Ar.Num GlobalTheory.CompanionTheory.Ar.Top GroundTheory.Heights₂.Heights.ModelLeaves
open ReciprocityTheory.ChartRestriction.G.Geo (HermLine IsSmoothHerm IsArithVar IsHorizontal mcPts mCoordIdeal IsIntersectionFamily IsIntersectionSystem IntersectionSystem ptsIntegral geoNum charOf recR arInt ChartBundle chartRing)
namespace GlobalTheory.CompanionTheory.Ar.Num
end GlobalTheory.CompanionTheory.Ar.Num


