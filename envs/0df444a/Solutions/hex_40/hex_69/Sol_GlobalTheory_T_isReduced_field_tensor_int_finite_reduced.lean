-- Prove2me | solution 1 for GlobalTheory.T.isReduced_field_tensor_int_finite_reduced
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T12:48:02.647035+00:00
-- url     : https://prove2.me/submissions/a5a0ac39-4d8b-44c9-8d02-0cb92062b1c6

import Mathlib
import Definitions.hex_e4.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsReducedFieldTensorIntFiniteReduced
import Mathlib
import Definitions.hex_82.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsReducedFieldTensorIntFiniteReducedStatement
import Theorems.hex_b1.hex_6c.Thm_GlobalTheory_FinRedTensor_isReduced_field_tensor_finite


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField
open scoped TensorProduct
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (A : Type) [CommRing A] [Finite A] [IsReduced A] (k : Type) [Field k], IsReduced (k ⊗[ℤ] A) := by
  first | exact @GlobalTheory.FinRedTensor.isReduced_field_tensor_finite | exact GlobalTheory.FinRedTensor.isReduced_field_tensor_finite | (intros; apply GlobalTheory.FinRedTensor.isReduced_field_tensor_finite <;> assumption)
end _root_.GlobalTheory.T
