-- Prove2me | Definitions.hex_e8.hex_da.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_FlagM3FromLocalStatement
-- name    : Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_FlagM3FromLocalStatement
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-29T10:26:57.239797+00:00
-- url     : https://prove2.me/theorems/e8dab8dc-727b-5ce9-b75b-93353427b4db
-- title:
--   Flag M3 From Local Statement
-- statement:
--   Definitions and structural lemmas for Flag M3 From Local Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/DivisibilityProofs/FlagM3FromLocalStatement.lean

import Mathlib
import Definitions.hex_7f.hex_2a.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_FlagM3FromLocal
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


