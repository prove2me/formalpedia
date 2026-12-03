-- Prove2me | Definitions.hex_eb.hex_66.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_LinkedTowerPowerSumStatement
-- name    : Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_LinkedTowerPowerSumStatement
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-03T08:05:25.148149+00:00
-- url     : https://prove2.me/theorems/eb66a5ca-4b9c-50a2-a65c-0e2d1e9940d0
-- title:
--   Linked Tower Power Sum Statement
-- statement:
--   Definitions and structural lemmas for Linked Tower Power Sum Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/DivisibilityProofs/LinkedTowerPowerSumStatement.lean

import Mathlib
import Definitions.hex_ba.hex_e7.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_LinkedTowerPowerSum
import Definitions.hex_78.hex_97.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_LocalAtPlaces
import Definitions.hex_1c.hex_40.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_StatementsFlagIndependence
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


