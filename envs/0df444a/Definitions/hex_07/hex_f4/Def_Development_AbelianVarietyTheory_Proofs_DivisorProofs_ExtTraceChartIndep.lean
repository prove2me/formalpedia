-- Prove2me | Definitions.hex_07.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExtTraceChartIndep
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExtTraceChartIndep
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-07T19:19:08.763317+00:00
-- url     : https://prove2.me/theorems/07f43cb5-e6ce-577d-a9d8-60453e63a9e3
-- title:
--   Ext Trace Chart Indep
-- statement:
--   Definitions and structural lemmas for Ext Trace Chart Indep, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExtTraceChartIndep.lean

import Mathlib
import Definitions.hex_3d.hex_13.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsPosFrameQuotIn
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
open Set Matrix Filter Topology
open ReciprocityTheory.L2DbarEstimates (V)
open GlobalTheory.HermFrame GlobalTheory.CxForm GlobalTheory.SecForm
open GlobalTheory.GoodMetric (coordVec)
open scoped ContDiff ComplexOrder
namespace GlobalTheory.SecForm
end GlobalTheory.SecForm


