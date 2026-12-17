-- Prove2me | Definitions.hex_0e.hex_87.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FubiniStudyWeightIncrementSemiPositiveCurvature
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_FubiniStudyWeightIncrementSemiPositiveCurvature
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T12:35:02.267979+00:00
-- url     : https://prove2.me/theorems/0e870565-1c19-577e-ade5-02d561dbb558
-- title:
--   Fubini Study Weight Increment Semi Positive Curvature
-- statement:
--   Definitions and structural lemmas for Fubini Study Weight Increment Semi Positive Curvature, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FubiniStudyWeightIncrementSemiPositiveCurvature.lean

import Mathlib
import Definitions.hex_46.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsRatioOfWeight
import Definitions.hex_a4.hex_56.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__GeometricallyConnectedOfIsIsoRestrict_f3ea578707b0384e
import Definitions.hex_6e.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HermLineBundlePairNormIndependentOfFrames
import Definitions.hex_fe.hex_60.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SectionLocalFunctionContinuousOnHolomorphicChartStatement
import Definitions.hex_9f.hex_da.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RegularNonvanishingLocusSectionPropertiesStatement
import Definitions.hex_41.hex_a3.Def_ReciprocityTheory_L2DbarEstimates_PlurisubharmonicCharts_AApproxC
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace Filter Topology MeasureTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.ArInt GlobalTheory.CxPts GlobalTheory.Cartier GlobalTheory.VolBr GlobalTheory.HSAmp
set_option autoImplicit false
set_option maxHeartbeats 800000
namespace GlobalTheory.HSAmp
open ReciprocityTheory.L2DbarEstimates ReciprocityTheory.L2DbarEstimates.Y
end GlobalTheory.HSAmp


