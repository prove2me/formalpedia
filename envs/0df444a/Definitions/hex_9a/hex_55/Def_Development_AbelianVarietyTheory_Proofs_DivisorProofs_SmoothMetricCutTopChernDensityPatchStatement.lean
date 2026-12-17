-- Prove2me | Definitions.hex_9a.hex_55.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmoothMetricCutTopChernDensityPatchStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmoothMetricCutTopChernDensityPatchStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T10:21:14.17937+00:00
-- url     : https://prove2.me/theorems/9a556b40-d16f-594b-9b33-168e4ebecb60
-- title:
--   Smooth Metric Cut Top Chern Density Patch Statement
-- statement:
--   Definitions and structural lemmas for Smooth Metric Cut Top Chern Density Patch Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SmoothMetricCutTopChernDensityPatchStatement.lean

import Mathlib
import Definitions.hex_0b.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmoothMetricCutTopChernDensityPatch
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


