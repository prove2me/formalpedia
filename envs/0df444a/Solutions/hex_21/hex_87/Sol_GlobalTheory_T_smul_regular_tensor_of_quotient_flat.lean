-- Prove2me | solution 1 for GlobalTheory.T.smul_regular_tensor_of_quotient_flat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T02:20:46.567103+00:00
-- url     : https://prove2.me/submissions/6865c13b-e94a-45e5-a610-0a853b1e46f1

import Mathlib
import Definitions.hex_e2.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmulRegularTensorOfQuotientFlat
import Mathlib
import Definitions.hex_01.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmulRegularTensorOfQuotientFlatStatement
import Theorems.hex_9e.hex_d6.Thm_GlobalTheory_isSMulRegular_tensor_of_flat_quot


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open TensorProduct
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (A : Type) [CommRing A] (f : A) (M : Type) [AddCommGroup M] [Module A M],
  IsSMulRegular M f → Module.Flat (A ⧸ Ideal.span {f}) (TensorProduct A (A ⧸ Ideal.span {f}) M) →
  ∀ (N : Type) [AddCommGroup N] [Module A N], IsSMulRegular N f → IsSMulRegular (TensorProduct A N M) f := by
  first | exact @GlobalTheory.isSMulRegular_tensor_of_flat_quot | exact GlobalTheory.isSMulRegular_tensor_of_flat_quot | (intros; apply GlobalTheory.isSMulRegular_tensor_of_flat_quot <;> assumption)
end _root_.GlobalTheory.T
