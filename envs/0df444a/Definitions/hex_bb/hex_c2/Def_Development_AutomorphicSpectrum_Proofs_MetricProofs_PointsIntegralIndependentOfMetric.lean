-- Prove2me | Definitions.hex_bb.hex_c2.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_PointsIntegralIndependentOfMetric
-- name    : Development_AutomorphicSpectrum_Proofs_MetricProofs_PointsIntegralIndependentOfMetric
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-29T14:59:08.690232+00:00
-- url     : https://prove2.me/theorems/bbc26c8e-4475-5d96-89ad-c2b42e2f6fa5
-- title:
--   Points Integral Independent Of Metric
-- statement:
--   Definitions and structural lemmas for Points Integral Independent Of Metric, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/PointsIntegralIndependentOfMetric.lean

import Mathlib
import Definitions.hex_b4.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterNamed
import Definitions.hex_23.hex_f7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterSt
import Definitions.hex_be.hex_7b.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterRes
import Definitions.hex_f8.hex_01.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_BlowupProjections_BlowupProjStatement
import Definitions.hex_4a.hex_3a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_MoriwakiSt
import Definitions.hex_07.hex_91.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsArith
import Definitions.hex_1c.hex_ef.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsPieceDegree
import Definitions.hex_a9.hex_83.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsEmbeddingPieces
import Definitions.hex_b9.hex_af.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_Statements
import Definitions.hex_b0.hex_c8.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StatementsPushDown
import Definitions.hex_b2.hex_4d.Def_GroundTheory_HeightsAndTheta_Heights_SemipositiveHeights_MetricLocal
import Definitions.hex_bb.hex_16.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_IntersectionNumberMetricChange
import Definitions.hex_ca.hex_e6.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ExistsSmoothWeightConstNearEmbeddings
import Definitions.hex_fc.hex_7a.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_IntersectionLocConstTrivial
import Definitions.hex_be.hex_12.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_PointsIntegralZeroOfLocallyConstantStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry Filter Topology NumberField
namespace GlobalTheory.CompanionTheory.Ar.Giv
section FactorChange
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
end FactorChange
end GlobalTheory.CompanionTheory.Ar.Giv


