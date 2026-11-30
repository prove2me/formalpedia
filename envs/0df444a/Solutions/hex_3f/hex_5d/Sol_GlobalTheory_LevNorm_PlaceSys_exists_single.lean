-- Prove2me | solution 1 for GlobalTheory.LevNorm.PlaceSys.exists_single
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T04:11:28.450804+00:00
-- url     : https://prove2.me/submissions/de5a99f4-7c8b-48a3-ad49-d9f6d9da01bd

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
theorem _root_.solution (Q : P) (x : Z.K Q) : ∃ a : A, Z.p Q a = x ∧ ∀ Q', Q' ≠ Q → Z.p Q' a = 0 := by
  obtain ⟨b, hb⟩ := Z.surj Q x
  exact ⟨Z.e Q * b, by rw [map_mul, Z.e_self, one_mul, hb], fun Q' h => by rw [map_mul, Z.e_ne Q Q' h, zero_mul]⟩
end GlobalTheory.LevNorm.PlaceSys
