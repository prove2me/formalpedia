-- Prove2me | Definitions.hex_7d.hex_68.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ClosedFormsMulClosed
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ClosedFormsMulClosed
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-07T19:16:12.108287+00:00
-- url     : https://prove2.me/theorems/7d68e5cc-7848-5b1b-a179-0e037bdb0fe5
-- title:
--   Closed Forms Mul Closed
-- statement:
--   Definitions and structural lemmas for Closed Forms Mul Closed, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ClosedFormsMulClosed.lean

import Mathlib
import Definitions.hex_d5.hex_12.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsTypeIsRealConst_d34033258439b38c
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Set Matrix MeasureTheory
open GlobalTheory.HermFrame
open scoped ComplexOrder
set_option autoImplicit false
noncomputable section
open ReciprocityTheory.L2DbarEstimates (V)
open scoped ContDiff
open GlobalTheory.GoodMetric (coordVec)
namespace GlobalTheory.CxForm.FormMul
variable {n : ℕ}
variable {M : Type} [TopologicalSpace M]
end GlobalTheory.CxForm.FormMul


