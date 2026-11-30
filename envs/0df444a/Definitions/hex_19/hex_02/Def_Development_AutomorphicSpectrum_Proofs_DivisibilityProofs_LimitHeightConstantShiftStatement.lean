-- Prove2me | Definitions.hex_19.hex_02.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_LimitHeightConstantShiftStatement
-- name    : Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_LimitHeightConstantShiftStatement
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-29T09:06:37.913617+00:00
-- url     : https://prove2.me/theorems/19020828-db5f-497b-8d3c-da952dc4e35b
-- title:
--   Limit Height Constant Shift Statement
-- statement:
--   Definitions and structural lemmas for Limit Height Constant Shift Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/DivisibilityProofs/LimitHeightConstantShiftStatement.lean

import Mathlib
import Definitions.hex_54.hex_d4.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_LimitHeightConstantShift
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


