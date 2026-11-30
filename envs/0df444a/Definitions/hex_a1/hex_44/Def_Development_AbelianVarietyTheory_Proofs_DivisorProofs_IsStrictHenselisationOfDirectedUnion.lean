-- Prove2me | Definitions.hex_a1.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsStrictHenselisationOfDirectedUnion
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsStrictHenselisationOfDirectedUnion
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-27T11:58:54.939219+00:00
-- url     : https://prove2.me/theorems/a144172e-6cef-4f90-bea6-5ddcd2846f0b
-- title:
--   Is Strict Henselisation Of Directed Union
-- statement:
--   Definitions and structural lemmas for Is Strict Henselisation Of Directed Union, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsStrictHenselisationOfDirectedUnion.lean

import Mathlib
import Definitions.hex_60.hex_57.Def_Development_AbelianVarietyTheory_BlockTheory_CMModuli_ProjectiveSpaceOverSpec
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing
namespace GlobalTheory.StrictHensUnion
def DivIdx {A : Type} [CommRing A] (M : Submonoid A) : Type := M
def DivIdx.el {A : Type} [CommRing A] {M : Submonoid A} (x : DivIdx M) : A := ((show M from x) : A)
instance DivIdx.instPreorder {A : Type} [CommRing A] (M : Submonoid A) : Preorder (DivIdx M) where
  le x y := x.el ∣ y.el
  le_refl x := dvd_refl _
  le_trans _ _ _ h₁ h₂ := dvd_trans h₁ h₂
instance DivIdx.instIsDirected {A : Type} [CommRing A] (M : Submonoid A) :
    IsDirected (DivIdx M) (· ≤ ·) :=
  ⟨fun x y => ⟨(show M from ((show M from x) * (show M from y))), dvd_mul_right x.el y.el, dvd_mul_left y.el x.el⟩⟩
instance DivIdx.instNonempty {A : Type} [CommRing A] (M : Submonoid A) : Nonempty (DivIdx M) :=
  ⟨(1 : M)⟩
end GlobalTheory.StrictHensUnion


