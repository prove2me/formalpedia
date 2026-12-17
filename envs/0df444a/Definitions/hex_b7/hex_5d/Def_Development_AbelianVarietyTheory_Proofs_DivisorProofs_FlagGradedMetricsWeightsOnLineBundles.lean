-- Prove2me | Definitions.hex_b7.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagGradedMetricsWeightsOnLineBundles
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagGradedMetricsWeightsOnLineBundles
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T11:33:18.315971+00:00
-- url     : https://prove2.me/theorems/b75d71bf-8d75-5b60-9b32-baf4b5c6b8d4
-- title:
--   Flag Graded Metrics Weights On Line Bundles
-- statement:
--   Definitions and structural lemmas for Flag Graded Metrics Weights On Line Bundles, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FlagGradedMetricsWeightsOnLineBundles.lean

import Mathlib
import Definitions.hex_71.hex_3f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsMetricFrOfIsMetricOn
import Definitions.hex_12.hex_9a.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ChernDegreeComplex_0a34cd117852e841
import Definitions.hex_08.hex_62.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdaptedFrameEventuallyFrameNearComplexPoint
import Definitions.hex_8c.hex_69.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdaptedFullFlagFrameChangeDiagonalUnitsStatement
import Definitions.hex_f8.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlaggedBundleMetricGradedWeightFrameIndependentStatement
import Definitions.hex_d9.hex_16.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ComplexPointsSmoothAtLogUnitAddGradedLengthStatement
import Definitions.hex_3b.hex_77.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviFormGradedLengthSubLogUnitNormSqStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry MvPolynomial MeasureTheory Filter Topology
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.L2DbarEstimates (V)
open GlobalTheory GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.CxPts GlobalTheory.FlagBundle GlobalTheory.HermFrame GlobalTheory.GoodMetric GlobalTheory.CxForm GlobalTheory.LineForm GlobalTheory.ChernCalc
open scoped Matrix ContDiff ComplexOrder
set_option autoImplicit false
namespace GlobalTheory.ChernCalc
end GlobalTheory.ChernCalc


