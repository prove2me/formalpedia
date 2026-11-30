-- Prove2me | solution 1 for GlobalTheory.PrimLift.Etale.isOpen_graph
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T10:33:21.122995+00:00
-- url     : https://prove2.me/submissions/84f3df4b-6c0a-4688-b478-9131d45bdab9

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
theorem _root_.solution {P : Set X → (X → ℂ) → Prop} {O : Set X} {f : X → ℂ} (h : P O f) :
    IsOpen ((fun y => Etale.mk P y (f y)) '' O) :=
  TopologicalSpace.GenerateOpen.basic _ ⟨O, f, h, rfl⟩
end Etale
end GlobalTheory.PrimLift
