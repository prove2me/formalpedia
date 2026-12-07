-- Prove2me | Definitions.hex_b1.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChernAtTwoEq
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChernAtTwoEq
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-07T19:19:39.76469+00:00
-- url     : https://prove2.me/theorems/b10e6655-2467-5a8f-8335-d50d6c5e7a29
-- title:
--   Chern At Two Eq
-- statement:
--   Definitions and structural lemmas for Chern At Two Eq, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ChernAtTwoEq.lean

import Mathlib
import Definitions.hex_3d.hex_13.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsPosFrameQuotIn
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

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
namespace GlobalTheory.SecForm.ChernTwo
variable {n : ℕ}
def four (f : Fin n → Fin n → Fin n → Fin n → ℂ) : Ev n :=
  ∑ a, ∑ b, ∑ c, ∑ d, f a b c d • (sym (a, b) * sym (c, d))
end GlobalTheory.SecForm.ChernTwo
namespace GlobalTheory.SecForm
open ChernTwo
end GlobalTheory.SecForm


