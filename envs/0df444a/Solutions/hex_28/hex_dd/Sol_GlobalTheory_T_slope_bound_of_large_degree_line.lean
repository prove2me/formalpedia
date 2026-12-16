-- Prove2me | solution 1 for GlobalTheory.T.slope_bound_of_large_degree_line
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T14:52:42.718018+00:00
-- url     : https://prove2.me/submissions/2c8ea24d-9cb4-4fd6-a70b-6b992b109802

import Mathlib
import Definitions.hex_8e.hex_81.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_SlopeBoundOfLargeDegreeLine
import Definitions.hex_8a.hex_fe.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsThetaMeanSquareNorm
import Definitions.hex_92.hex_de.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_ZhangDimensionPushDownGrassmannianHeightBounds
import Definitions.hex_f7.hex_98.Def_GroundTheory_HeightsAndTheta_Heights_KernelsLattice
import Definitions.hex_45.hex_76.Def_GroundTheory_HeightsAndTheta_Heights_LatticeLemmas_StatementsBundles
import Definitions.hex_8b.hex_0d.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_SlopeBoundOfLargeDegreeLineStatement
import Theorems.hex_90.hex_ab.Thm_GlobalTheory_CompanionTheory_Ar_Sl_TopSlope_slopeBound


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField MeasureTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi
open GroundTheory.Heights₂.Heights TensorProduct
open GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Sl
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : LineOfLargeDegree.Statement → KeyDegSt → SlopeBoundSt ∧ Prov.LemmaS := by
  first | exact @GlobalTheory.CompanionTheory.Ar.Sl.TopSlope.slopeBound | exact GlobalTheory.CompanionTheory.Ar.Sl.TopSlope.slopeBound | (intros; apply GlobalTheory.CompanionTheory.Ar.Sl.TopSlope.slopeBound <;> assumption)
end _root_.GlobalTheory.T
