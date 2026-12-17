-- Prove2me | Definitions.hex_56.hex_80.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GoodMetricCutTopChernDensityPatchStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_GoodMetricCutTopChernDensityPatchStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T10:10:05.248646+00:00
-- url     : https://prove2.me/theorems/5680a7fc-01e2-5cc9-bfe5-dfdf8459e230
-- title:
--   Good Metric Cut Top Chern Density Patch Statement
-- statement:
--   Definitions and structural lemmas for Good Metric Cut Top Chern Density Patch Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GoodMetricCutTopChernDensityPatchStatement.lean

import Mathlib
import Definitions.hex_8a.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GoodMetricCutTopChernDensityPatch
import Definitions.hex_65.hex_79.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EndValuedForm11Coeffs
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


