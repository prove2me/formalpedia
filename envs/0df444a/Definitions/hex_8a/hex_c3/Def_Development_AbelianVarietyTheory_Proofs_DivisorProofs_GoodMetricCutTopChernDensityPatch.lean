-- Prove2me | Definitions.hex_8a.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GoodMetricCutTopChernDensityPatch
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_GoodMetricCutTopChernDensityPatch
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T09:19:40.016136+00:00
-- url     : https://prove2.me/theorems/8ac396af-62ff-5566-813d-8f4009d86b39
-- title:
--   Good Metric Cut Top Chern Density Patch
-- statement:
--   Definitions and structural lemmas for Good Metric Cut Top Chern Density Patch, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GoodMetricCutTopChernDensityPatch.lean

import Mathlib
import Definitions.hex_65.hex_79.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EndValuedForm11Coeffs
import Definitions.hex_36.hex_98.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TopFormIntegralOfSupportInHolomorphicChartStatement
import Definitions.hex_8d.hex_83.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegrableOnCutoffTopChernFormPoincareGrowthStatement
import Definitions.hex_92.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousMulTopChernFormIsTopDegreeStatement
import Definitions.hex_6e.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TopChernDensityHolomorphicChartEtaleStatement
import Definitions.hex_75.hex_83.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GoodPatchChartImagePropertiesStatement
import Definitions.hex_71.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GramMatrixSmoothIsUnitInHolomorphicChartStatement
import Definitions.hex_74.hex_30.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContDiffAtHolomorphicComplexChartOfSmoothAtStatement
import Definitions.hex_50.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DifferentiableOnHolomorphicChartTransEtaleChartStatement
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
noncomputable section


