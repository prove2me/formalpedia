-- Prove2me | Definitions.hex_2d.hex_1b.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_PieceDegreeOfIntersectionAndResolution
-- name    : Development_AutomorphicSpectrum_Proofs_MetricProofs_PieceDegreeOfIntersectionAndResolution
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-29T15:23:11.11812+00:00
-- url     : https://prove2.me/theorems/2d1bb5dc-c026-593e-a1ef-9cde722b7a84
-- title:
--   Piece Degree Of Intersection And Resolution
-- statement:
--   Definitions and structural lemmas for Piece Degree Of Intersection And Resolution, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/PieceDegreeOfIntersectionAndResolution.lean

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
import Definitions.hex_86.hex_bf.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_PointsIntegralUniqueEmbeddingStatement
import Definitions.hex_32.hex_fc.Def_Development_AutomorphicSpectrum_Proofs_AdelicProofs_UnitLogOrthogonalWeightConstantStatement
import Definitions.hex_f0.hex_d9.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_PointsIntegralIndependentOfMetricStatement
import Definitions.hex_de.hex_4c.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_SumOverEmbeddingsUnitInvarianceStatement
import Definitions.hex_57.hex_06.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PFsConjInvariant
import Definitions.hex_8e.hex_d6.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_StatementsAntisym
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry Filter Topology NumberField
namespace GlobalTheory.CompanionTheory.Ar.Giv
noncomputable section
def fsOfDegree {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] (A : HermLine ι) : HermLine ι :=
  HermLine.ofMetrics (fun k => fsMetric (ι k)) A.a
end
end GlobalTheory.CompanionTheory.Ar.Giv


