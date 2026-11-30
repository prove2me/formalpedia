-- Prove2me | Definitions.hex_2d.hex_4b.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ExistsRegularizationOfHodgeMetricStatement
-- name    : Development_AutomorphicSpectrum_Proofs_MetricProofs_ExistsRegularizationOfHodgeMetricStatement
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-29T17:21:45.103587+00:00
-- url     : https://prove2.me/theorems/2d4b73e8-abe9-55c8-9249-a9fa4841adbf
-- title:
--   Exists Regularization Of Hodge Metric Statement
-- statement:
--   Definitions and structural lemmas for Exists Regularization Of Hodge Metric Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/ExistsRegularizationOfHodgeMetricStatement.lean

import Mathlib
import Definitions.hex_0b.hex_95.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ExistsRegularizationOfHodgeMetric
import Mathlib
import Definitions.hex_04.hex_2b.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_PotentialsBoundedRegSettingEqReference
import Definitions.hex_cf.hex_d1.Def_GroundTheory_HeightsAndTheta_Heights_Regularisation_BoundedStatements
import Definitions.hex_23.hex_f7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterSt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField Matrix Filter Topology
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi
open GroundTheory.Heights₂.Heights.LowerBoundFree GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp
open ReciprocityTheory.AnForm (levi)


