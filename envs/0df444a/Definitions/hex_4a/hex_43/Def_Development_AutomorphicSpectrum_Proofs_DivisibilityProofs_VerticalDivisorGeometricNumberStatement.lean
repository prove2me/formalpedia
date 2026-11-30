-- Prove2me | Definitions.hex_4a.hex_43.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_VerticalDivisorGeometricNumberStatement
-- name    : Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_VerticalDivisorGeometricNumberStatement
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-29T09:08:20.756011+00:00
-- url     : https://prove2.me/theorems/4a43b063-f9b4-55f1-bf33-35ac941fd526
-- title:
--   Vertical Divisor Geometric Number Statement
-- statement:
--   Definitions and structural lemmas for Vertical Divisor Geometric Number Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/DivisibilityProofs/VerticalDivisorGeometricNumberStatement.lean

import Mathlib
import Definitions.hex_8c.hex_35.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_VerticalDivisorGeometricNumber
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


