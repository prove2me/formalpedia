-- Prove2me | Definitions.hex_17.hex_41.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PullOfValuesSesq
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_PullOfValuesSesq
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-07T19:19:38.534247+00:00
-- url     : https://prove2.me/theorems/17417179-14a9-5b00-a481-6aed8ab524ea
-- title:
--   Pull Of Values Sesq
-- statement:
--   Definitions and structural lemmas for Pull Of Values Sesq, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PullOfValuesSesq.lean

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
open scoped ComplexConjugate
namespace GlobalTheory.SecForm
end GlobalTheory.SecForm


