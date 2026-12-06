-- Prove2me | Definitions.hex_75.hex_83.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GoodPatchChartImagePropertiesStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_GoodPatchChartImagePropertiesStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-05T18:49:18.037454+00:00
-- url     : https://prove2.me/theorems/7583de20-5bff-58a3-a795-5854cff777d0
-- title:
--   Good Patch Chart Image Properties Statement
-- statement:
--   Definitions and structural lemmas for Good Patch Chart Image Properties Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GoodPatchChartImagePropertiesStatement.lean

import Mathlib
import Definitions.hex_67.hex_28.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GoodPatchChartImageProperties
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


