-- Prove2me | Definitions.hex_cd.hex_14.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChernAtTwoEqStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChernAtTwoEqStatement
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-07T19:22:26.017689+00:00
-- url     : https://prove2.me/theorems/cd140cca-8adf-53b2-b7d1-da34defbe387
-- title:
--   Chern At Two Eq Statement
-- statement:
--   Definitions and structural lemmas for Chern At Two Eq Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ChernAtTwoEqStatement.lean

import Mathlib
import Definitions.hex_b1.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChernAtTwoEq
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


