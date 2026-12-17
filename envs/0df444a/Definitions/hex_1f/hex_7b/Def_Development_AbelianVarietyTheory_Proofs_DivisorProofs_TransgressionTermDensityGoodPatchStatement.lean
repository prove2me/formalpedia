-- Prove2me | Definitions.hex_1f.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TransgressionTermDensityGoodPatchStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_TransgressionTermDensityGoodPatchStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T13:11:24.990523+00:00
-- url     : https://prove2.me/theorems/1f7b4a93-d4fc-58b7-845b-fccd9c3f6f05
-- title:
--   Transgression Term Density Good Patch Statement
-- statement:
--   Definitions and structural lemmas for Transgression Term Density Good Patch Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TransgressionTermDensityGoodPatchStatement.lean

import Mathlib
import Definitions.hex_5b.hex_51.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TransgressionTermDensityGoodPatch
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


