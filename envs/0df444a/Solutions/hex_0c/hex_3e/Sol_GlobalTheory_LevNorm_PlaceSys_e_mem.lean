-- Prove2me | solution 1 for GlobalTheory.LevNorm.PlaceSys.e_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T19:13:11.89096+00:00
-- url     : https://prove2.me/submissions/81a446ab-c414-43f4-a368-c19b5894d3ec

import Mathlib
import Definitions.hex_b8.hex_eb.Def_Formalism_LocalToGlobal_Divisibility_DefGroup
import Definitions.hex_65.hex_83.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsSingle

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Formalism.UG Formalism.L2.DIV
open GlobalTheory GlobalTheory.LevNorm
attribute [instance] PlaceSys.fK
open GlobalTheory.LevNorm.PlaceSys
variable {A : Type} [CommRing A] {S : Subring A} {P : Type} {k : P → Type} [∀ Q, Field (k Q)] {r : ∀ Q, S →+* k Q}
  (Z : PlaceSys A S P k r)
namespace GlobalTheory.LevNorm.PlaceSys
theorem _root_.solution (Q : P) : Z.e Q ∈ S := (Z.int _).2 fun Q' => by
  by_cases h : Q' = Q
  · subst h; rw [Z.e_self]; exact one_mem _
  · rw [Z.e_ne Q Q' h]; exact zero_mem _
end GlobalTheory.LevNorm.PlaceSys
