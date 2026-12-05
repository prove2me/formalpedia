-- Prove2me | solution 1 for WeilConjectures.Etale.etale_tensorMap
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-11-30T18:52:01.780079+00:00
-- url     : https://prove2.me/submissions/b09c6b6d-c295-4d00-9afa-282355e9ffc6

import Mathlib
import Definitions.hex_b7.hex_b6.Def_WeilConjectures_Etale_RationalPointBaseChange

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.etale_tensorMap`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

open TensorProduct

namespace WeilConjectures.Etale

universe u v w

section BaseChange

attribute [local instance] Algebra.TensorProduct.rightAlgebra

variable (A : Type u) (B : Type v) (C : Type w) (A₁ : Type*) [CommRing A] [CommRing B] [CommRing C]
  [CommRing A₁] [Algebra A B] [Algebra B C] [Algebra A C] [IsScalarTower A B C] [Algebra A A₁]

set_option backward.isDefEq.respectTransparency false in

/-- Base change of an étale map of algebras -/
theorem _root_.solution [Algebra.Etale B C] :
    letI : Algebra (A₁ ⊗[A] B) (A₁ ⊗[A] C) := (tensorMap A B C A₁).toRingHom.toAlgebra
    Algebra.Etale (A₁ ⊗[A] B) (A₁ ⊗[A] C) := by
  let _ : Algebra (A₁ ⊗[A] B) (A₁ ⊗[A] C) := (tensorMap A B C A₁).toRingHom.toAlgebra
  let _ : Algebra B (A₁ ⊗[A] C) := ((algebraMap C (A₁ ⊗[A] C)).comp (algebraMap B C)).toAlgebra
  have : IsScalarTower B C (A₁ ⊗[A] C) := IsScalarTower.of_algebraMap_eq (fun _ ↦ rfl)
  have : IsScalarTower B (A₁ ⊗[A] B) (A₁ ⊗[A] C) := IsScalarTower.of_algebraMap_eq (fun b ↦ by
    change (1 : A₁) ⊗ₜ[A] (algebraMap B C b) = (tensorMap A B C A₁) ((1 : A₁) ⊗ₜ b)
    simp)
  have : IsScalarTower A₁ (A₁ ⊗[A] B) (A₁ ⊗[A] C) := IsScalarTower.of_algebraMap_eq (fun a ↦ by
    change a ⊗ₜ[A] (1 : C) = (tensorMap A B C A₁) (a ⊗ₜ 1)
    simp)
  have : IsScalarTower A (A₁ ⊗[A] B) (A₁ ⊗[A] C) := IsScalarTower.of_algebraMap_eq (fun a ↦ by
    change algebraMap A (A₁ ⊗[A] C) a = (tensorMap A B C A₁) (algebraMap A _ a)
    simp)
  have h2 : Algebra.IsPushout A C A₁ (A₁ ⊗[A] C) := inferInstance
  have h3 : Algebra.IsPushout B C (A₁ ⊗[A] B) (A₁ ⊗[A] C) :=
    (Algebra.IsPushout.comp_iff A B A₁ (A₁ ⊗[A] B) (T := C) (T' := A₁ ⊗[A] C)).1 h2
  have h4 : Algebra.IsPushout B (A₁ ⊗[A] B) C (A₁ ⊗[A] C) := h3.symm
  exact Algebra.Etale.of_equiv (Algebra.IsPushout.equiv B (A₁ ⊗[A] B) C (A₁ ⊗[A] C))

end BaseChange

end WeilConjectures.Etale

end
