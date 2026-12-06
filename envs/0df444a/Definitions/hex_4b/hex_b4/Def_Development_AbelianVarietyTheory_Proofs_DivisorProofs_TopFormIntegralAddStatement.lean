-- Prove2me | Definitions.hex_4b.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TopFormIntegralAddStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_TopFormIntegralAddStatement
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-05T19:06:41.828864+00:00
-- url     : https://prove2.me/theorems/4bb4a64c-7f59-5942-8a01-8f23fa1b0d10
-- title:
--   Top Form Integral Add Statement
-- statement:
--   Definitions and structural lemmas for Top Form Integral Add Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TopFormIntegralAddStatement.lean

import Mathlib
import Definitions.hex_f5.hex_30.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TopFormIntegralAdd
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


