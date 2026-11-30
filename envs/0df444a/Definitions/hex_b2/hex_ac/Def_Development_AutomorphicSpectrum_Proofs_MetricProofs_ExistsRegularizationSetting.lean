-- Prove2me | Definitions.hex_b2.hex_ac.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ExistsRegularizationSetting
-- name    : Development_AutomorphicSpectrum_Proofs_MetricProofs_ExistsRegularizationSetting
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-29T16:59:21.838239+00:00
-- url     : https://prove2.me/theorems/b2acdac9-19d1-5a21-a2ae-f5dfe95fd260
-- title:
--   Exists Regularization Setting
-- statement:
--   Definitions and structural lemmas for Exists Regularization Setting, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/ExistsRegularizationSetting.lean

import Mathlib
import Definitions.hex_04.hex_2b.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_PotentialsBoundedRegSettingEqReference
import Definitions.hex_cf.hex_d1.Def_GroundTheory_HeightsAndTheta_Heights_Regularisation_BoundedStatements
import Definitions.hex_23.hex_f7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterSt
import Definitions.hex_48.hex_f0.Def_GroundTheory_HeightsAndTheta_Heights_Regularisation_PMaxOscillation
import Definitions.hex_4c.hex_af.Def_GroundTheory_HeightsAndTheta_Heights_Regularisation_PMollifierLowerBound
import Definitions.hex_d3.hex_bf.Def_GroundTheory_HeightsAndTheta_Heights_Regularisation_PBoundedChartComparison
import Definitions.hex_70.hex_26.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ExistsSmoothConjInvariantMetric
import Definitions.hex_f6.hex_1a.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ExistsConjInvariantMollifier
import Definitions.hex_c8.hex_7b.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ExistsPotentialChartsWithRadii
import Definitions.hex_4c.hex_5a.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_AdaptedSubsetsForPotentialCharts
import Definitions.hex_00.hex_fd.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ExistsCutoffFamilySymmetric
import Definitions.hex_b8.hex_da.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_SymmetricChartsOfRegularization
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


