-- Prove2me | Definitions.hex_d5.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagBundleFibreIntegralPullbackMulFibreClass
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagBundleFibreIntegralPullbackMulFibreClass
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-18T00:55:35.904298+00:00
-- url     : https://prove2.me/theorems/d5025657-b79e-53b7-8a55-cb677c0f4d3c
-- title:
--   Flag Bundle Fibre Integral Pullback Mul Fibre Class
-- statement:
--   Definitions and structural lemmas for Flag Bundle Fibre Integral Pullback Mul Fibre Class, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FlagBundleFibreIntegralPullbackMulFibreClass.lean

import Mathlib
import Definitions.hex_71.hex_3f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsMetricFrOfIsMetricOn
import Definitions.hex_12.hex_9a.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ChernDegreeComplex_0a34cd117852e841
import Definitions.hex_ad.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmoothFormsCalculusHolomorphicAtlas
import Definitions.hex_7c.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VarietyComplexPointsMapIsHolomorphicStatement
import Definitions.hex_3d.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FullFlagGradedLineChernFormsSmoothDbarClosedStatement
import Definitions.hex_a9.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFlaggedBundleMetricPullGramRefinementStatement
import Definitions.hex_29.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdaptedFrameEventuallyFrameNearComplexPointStatement
import Definitions.hex_58.hex_0c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_BsLApply
import Definitions.hex_44.hex_90.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnivEqOfLocalPreimageEq
import Definitions.hex_0c.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousOnDens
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
noncomputable section
namespace GlobalTheory.ChernCalc
end GlobalTheory.ChernCalc


