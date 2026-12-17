-- Prove2me | Definitions.hex_0b.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmoothMetricCutTopChernDensityPatch
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmoothMetricCutTopChernDensityPatch
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T09:41:39.326686+00:00
-- url     : https://prove2.me/theorems/0bc8798b-2982-5a26-8459-1e32f8c629ea
-- title:
--   Smooth Metric Cut Top Chern Density Patch
-- statement:
--   Definitions and structural lemmas for Smooth Metric Cut Top Chern Density Patch, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SmoothMetricCutTopChernDensityPatch.lean

import Mathlib
import Definitions.hex_65.hex_79.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EndValuedForm11Coeffs
import Definitions.hex_36.hex_98.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TopFormIntegralOfSupportInHolomorphicChartStatement
import Definitions.hex_dd.hex_76.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegrableOnCutoffTopChernFormSmoothGramStatement
import Definitions.hex_74.hex_30.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContDiffAtHolomorphicComplexChartOfSmoothAtStatement
import Definitions.hex_50.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DifferentiableOnHolomorphicChartTransEtaleChartStatement
import Definitions.hex_71.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GramMatrixSmoothIsUnitInHolomorphicChartStatement
import Definitions.hex_6e.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TopChernDensityHolomorphicChartEtaleStatement
import Definitions.hex_92.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousMulTopChernFormIsTopDegreeStatement
import Definitions.hex_75.hex_83.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GoodPatchChartImagePropertiesStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Topology GlobalTheory GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.CxPts GlobalTheory.ChartGlue GlobalTheory.FlagBundle GlobalTheory.HermFrame GlobalTheory.GoodMetric GlobalTheory.GoodTop
open ReciprocityTheory.L2DbarEstimates (V)
open scoped ContDiff Matrix
set_option autoImplicit false
namespace GlobalTheory.GoodTop
end GlobalTheory.GoodTop


