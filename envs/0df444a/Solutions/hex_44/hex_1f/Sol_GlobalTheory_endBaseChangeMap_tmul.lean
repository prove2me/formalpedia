-- Prove2me | solution 1 for GlobalTheory.endBaseChangeMap_tmul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T12:19:00.318338+00:00
-- url     : https://prove2.me/submissions/42a3c6fd-44d1-4897-9c4e-4532e86d769f

import Mathlib
import Definitions.hex_16.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AzumayaBaseChange

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct
open Function
open GlobalTheory
open TensorProduct MulOpposite
variable (A S Λ : Type) [CommRing A] [CommRing S] [Algebra A S] [Ring Λ] [Algebra A Λ]
namespace GlobalTheory
theorem _root_.solution (s : S) (f : Module.End A Λ) :
    endBaseChangeMap A S Λ (s ⊗ₜ f) = s • f.baseChange S := by
  simp [endBaseChangeMap]
end GlobalTheory
