-- Prove2me | Definitions.hex_56.hex_c1.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_LocalBruhatCellAnalyticCoordinatesStatement
-- name    : Development_AutomorphicSpectrum_Proofs_MetricProofs_LocalBruhatCellAnalyticCoordinatesStatement
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-27T09:59:10.613313+00:00
-- url     : https://prove2.me/theorems/56c19913-b0c8-4e49-9618-2b489466f22f
-- title:
--   Local Bruhat Cell Analytic Coordinates Statement
-- statement:
--   Definitions and structural lemmas for Local Bruhat Cell Analytic Coordinates Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/LocalBruhatCellAnalyticCoordinatesStatement.lean

import Mathlib
import Definitions.hex_2b.hex_c0.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_LocalBruhatCellAnalyticCoordinates
import Definitions.hex_8b.hex_9c.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_IsTwiceDifferentiableAt
import Definitions.hex_19.hex_15.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_CompRightEqZero
import Definitions.hex_32.hex_13.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_KappaSt
import Definitions.hex_5f.hex_82.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_StatementsFibreLocal
import Definitions.hex_1b.hex_bf.Def_GroundTheory_HeightsAndTheta_Heights_Antisymmetric_Statements
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial MeasureTheory Filter Topology Matrix ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P GlobalTheory.CompanionTheory.Ar.PB GroundTheory.Heights₂.Heights
open scoped ComplexOrder


