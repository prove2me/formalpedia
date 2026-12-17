-- Prove2me | Definitions.hex_d1.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TransgressionTopChernFormGoodPatch
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_TransgressionTopChernFormGoodPatch
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T13:36:06.414076+00:00
-- url     : https://prove2.me/theorems/d1f88cd3-1083-541f-ba90-7781a23dbf2d
-- title:
--   Transgression Top Chern Form Good Patch
-- statement:
--   Definitions and structural lemmas for Transgression Top Chern Form Good Patch, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TransgressionTopChernFormGoodPatch.lean

import Mathlib
import Definitions.hex_65.hex_79.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EndValuedForm11Coeffs
import Definitions.hex_9a.hex_55.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmoothMetricCutTopChernDensityPatchStatement
import Definitions.hex_56.hex_80.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GoodMetricCutTopChernDensityPatchStatement
import Definitions.hex_1f.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TransgressionTermDensityGoodPatchStatement
import Definitions.hex_0e.hex_06.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GoodMetricLocalTransgressionFormulaStatement
import Definitions.hex_75.hex_83.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GoodPatchChartImagePropertiesStatement
import Definitions.hex_71.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GramMatrixSmoothIsUnitInHolomorphicChartStatement
import Definitions.hex_74.hex_30.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContDiffAtHolomorphicComplexChartOfSmoothAtStatement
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
namespace GlobalTheory.GoodTop
end GlobalTheory.GoodTop


