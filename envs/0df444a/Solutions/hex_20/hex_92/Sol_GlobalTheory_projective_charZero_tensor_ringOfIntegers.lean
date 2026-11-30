-- Prove2me | solution 1 for GlobalTheory.projective_charZero_tensor_ringOfIntegers
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T13:29:12.63486+00:00
-- url     : https://prove2.me/submissions/afeff61b-da5c-4827-8640-fbeb41737d7e

import Mathlib
import Definitions.hex_7c.hex_37.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProjectiveCharZeroTensorRingOfIntegers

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
open GlobalTheory
namespace GlobalTheory
theorem _root_.solution : ∀ (F : Type) [Field F] [NumberField F] (k : Type) [Field k]
    [CharZero k] (M : Type 1) [AddCommGroup M] [Module (k ⊗[ℤ] 𝓞 F) M], Module.Projective (k ⊗[ℤ] 𝓞 F) M := by
  intro F _ _ k _ _ M _ _
  exact Module.projective_of_isSemisimpleRing _ _
end GlobalTheory
