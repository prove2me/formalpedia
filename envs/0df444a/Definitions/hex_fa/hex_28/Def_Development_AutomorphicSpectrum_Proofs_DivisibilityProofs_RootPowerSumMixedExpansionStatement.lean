-- Prove2me | Definitions.hex_fa.hex_28.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_RootPowerSumMixedExpansionStatement
-- name    : Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_RootPowerSumMixedExpansionStatement
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-29T09:34:28.530568+00:00
-- url     : https://prove2.me/theorems/fa28ada5-ed16-5f4c-b58f-90e4cbf8b80b
-- title:
--   Root Power Sum Mixed Expansion Statement
-- statement:
--   Definitions and structural lemmas for Root Power Sum Mixed Expansion Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/DivisibilityProofs/RootPowerSumMixedExpansionStatement.lean

import Mathlib
import Definitions.hex_35.hex_e4.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_RootPowerSumMixedExpansion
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


