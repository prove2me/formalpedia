-- Prove2me | Definitions.hex_f1.hex_53.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_PowerSumTermDiscreteValuationStatement
-- name    : Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_PowerSumTermDiscreteValuationStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-02T09:43:01.087658+00:00
-- url     : https://prove2.me/theorems/f1537cf0-6c8c-5c8e-bd95-3b8da648fef5
-- title:
--   Power Sum Term Discrete Valuation Statement
-- statement:
--   Definitions and structural lemmas for Power Sum Term Discrete Valuation Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/DivisibilityProofs/PowerSumTermDiscreteValuationStatement.lean

import Mathlib
import Definitions.hex_3a.hex_75.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_PowerSumTermDiscreteValuation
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


