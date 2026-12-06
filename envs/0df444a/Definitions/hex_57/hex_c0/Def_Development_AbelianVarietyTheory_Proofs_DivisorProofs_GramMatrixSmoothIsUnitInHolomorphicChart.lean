-- Prove2me | Definitions.hex_57.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GramMatrixSmoothIsUnitInHolomorphicChart
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_GramMatrixSmoothIsUnitInHolomorphicChart
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-05T19:00:06.383263+00:00
-- url     : https://prove2.me/theorems/57c094f1-2fb3-551d-9793-d62eb6509d77
-- title:
--   Gram Matrix Smooth Is Unit In Holomorphic Chart
-- statement:
--   Definitions and structural lemmas for Gram Matrix Smooth Is Unit In Holomorphic Chart, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GramMatrixSmoothIsUnitInHolomorphicChart.lean

import Mathlib
import Definitions.hex_65.hex_79.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EndValuedForm11Coeffs
import Definitions.hex_98.hex_62.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContDiffAtHolomorphicComplexChartOfSmoothAt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology GlobalTheory GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.CxPts GlobalTheory.ChartGlue GlobalTheory.FlagBundle GlobalTheory.HermFrame GlobalTheory.GoodMetric GlobalTheory.GoodTop
open ReciprocityTheory.L2DbarEstimates (V)
open scoped ContDiff Matrix ComplexOrder
namespace GlobalTheory.GoodTop
end GlobalTheory.GoodTop


