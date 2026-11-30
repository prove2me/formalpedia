-- Prove2me | Definitions.hex_8d.hex_c8.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_FrobeniusShapeOfSidePreservingStatement
-- name    : Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_FrobeniusShapeOfSidePreservingStatement
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-29T09:07:19.329729+00:00
-- url     : https://prove2.me/theorems/8dc81b36-74f6-5922-aa42-d0dc433a075a
-- title:
--   Frobenius Shape Of Side Preserving Statement
-- statement:
--   Definitions and structural lemmas for Frobenius Shape Of Side Preserving Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/DivisibilityProofs/FrobeniusShapeOfSidePreservingStatement.lean

import Mathlib
import Definitions.hex_49.hex_87.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_FrobeniusShapeOfSidePreserving
import Definitions.hex_78.hex_97.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_LocalAtPlaces
import Definitions.hex_1c.hex_40.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_StatementsFlagIndependence
import Definitions.hex_48.hex_f8.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_Cartier
import Definitions.hex_b4.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterNamed
import Definitions.hex_97.hex_c3.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_HeckeSectionsIsotropicCommutatorPairingPower
import Definitions.hex_3e.hex_a5.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_IsCompactUnitaryPointsAtPlaceFstMemCompact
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
open NumberField


