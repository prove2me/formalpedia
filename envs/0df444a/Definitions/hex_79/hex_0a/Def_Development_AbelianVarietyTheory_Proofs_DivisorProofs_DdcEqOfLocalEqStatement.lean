-- Prove2me | Definitions.hex_79.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DdcEqOfLocalEqStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_DdcEqOfLocalEqStatement
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-07T19:21:34.068298+00:00
-- url     : https://prove2.me/theorems/790a320a-97e7-54bb-92cd-1047a0d1c23f
-- title:
--   Ddc Eq Of Local Eq Statement
-- statement:
--   Definitions and structural lemmas for Ddc Eq Of Local Eq Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DdcEqOfLocalEqStatement.lean

import Mathlib
import Definitions.hex_93.hex_23.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DdcEqOfLocalEq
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


