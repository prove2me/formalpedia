-- Prove2me | Definitions.hex_8c.hex_62.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContDiffOnExtTraceStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContDiffOnExtTraceStatement
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-07T19:21:45.598092+00:00
-- url     : https://prove2.me/theorems/8c62e6b9-d3de-52b1-9559-da949b8bfd13
-- title:
--   Cont Diff On Ext Trace Statement
-- statement:
--   Definitions and structural lemmas for Cont Diff On Ext Trace Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ContDiffOnExtTraceStatement.lean

import Mathlib
import Definitions.hex_ef.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContDiffOnExtTrace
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
open Set Matrix Filter Topology
open ReciprocityTheory.L2DbarEstimates (V)
open GlobalTheory.HermFrame GlobalTheory.CxForm GlobalTheory.SecForm
open GlobalTheory.GoodMetric (coordVec)
open scoped ContDiff ComplexOrder


