-- Prove2me | Definitions.hex_39.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChernAtOneEq
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChernAtOneEq
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-07T19:19:00.6195+00:00
-- url     : https://prove2.me/theorems/39c7882f-3e37-5b09-995d-0ad54d03e5f9
-- title:
--   Chern At One Eq
-- statement:
--   Definitions and structural lemmas for Chern At One Eq, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ChernAtOneEq.lean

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
set_option autoImplicit false
namespace GlobalTheory.SecForm
end GlobalTheory.SecForm


