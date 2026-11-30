-- Prove2me | Definitions.hex_56.hex_0f.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_IntersectionNumberFieldEquiv
-- name    : Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_IntersectionNumberFieldEquiv
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-29T10:06:05.199402+00:00
-- url     : https://prove2.me/theorems/560f3bc9-29d0-50ce-a9e0-0f0578aaa897
-- title:
--   Intersection Number Field Equiv
-- statement:
--   Definitions and structural lemmas for Intersection Number Field Equiv, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/DivisibilityProofs/IntersectionNumberFieldEquiv.lean

import Mathlib
import Definitions.hex_78.hex_97.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_LocalAtPlaces
import Definitions.hex_1c.hex_40.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_StatementsFlagIndependence
import Definitions.hex_e1.hex_75.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PGenFibNef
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


