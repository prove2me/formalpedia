-- Prove2me | Definitions.hex_22.hex_10.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OfValuesMulOfValuesStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_OfValuesMulOfValuesStatement
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-07T19:21:12.053843+00:00
-- url     : https://prove2.me/theorems/2210c791-bef9-5fa8-bfdd-693f29c3d30a
-- title:
--   Of Values Mul Of Values Statement
-- statement:
--   Definitions and structural lemmas for Of Values Mul Of Values Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/OfValuesMulOfValuesStatement.lean

import Mathlib
import Definitions.hex_01.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OfValuesMulOfValues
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


