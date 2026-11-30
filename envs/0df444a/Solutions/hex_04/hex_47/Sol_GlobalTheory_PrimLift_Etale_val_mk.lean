-- Prove2me | solution 1 for GlobalTheory.PrimLift.Etale.val_mk
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T10:36:57.370885+00:00
-- url     : https://prove2.me/submissions/af560d26-f822-4933-a735-3afa6e884e31

import Mathlib
import Definitions.hex_8e.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsOpenGraph

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.PrimLift
variable {X : Type} [TopologicalSpace X]
namespace GlobalTheory.PrimLift
namespace Etale
theorem _root_.solution (P : Set X → (X → ℂ) → Prop) (y : X) (c : ℂ) :
    (Etale.mk P y c).val = c := rfl
end Etale
end GlobalTheory.PrimLift
