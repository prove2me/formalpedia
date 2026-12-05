-- Prove2me | solution 1 for WeilConjectures.PoincareDuality.AcycLocal.exists_K1
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-01T22:30:26.485421+00:00
-- url     : https://prove2.me/submissions/e5c1f0d5-d414-41dd-9da8-1dd51d33402b

import Mathlib

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.PoincareDuality.AcycLocal.exists_K1`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section
set_option autoImplicit false
set_option linter.style.haveILetI false

open Polynomial IsLocalRing
open scoped TensorProduct

namespace WeilConjectures.PoincareDuality.AcycLocal

section Residue

variable {A : Type}
  [CommRing A]
  [IsLocalRing A]

end Residue

section A1

variable {A : Type}
  [CommRing A]
  [IsLocalRing A]
  [IsSepClosed (ResidueField A)]

end A1

/-- Finite free algebras have a point over a finite field extension -/
theorem _root_.solution {A A₁ K : Type} [CommRing A] [CommRing A₁] [Nontrivial A₁] [Algebra A A₁]
    [Module.Free A A₁] [Module.Finite A A₁] [Field K] (φ : A →+* K) :
    ∃ (K₁ : Type) (_ : Field K₁) (_ : Algebra K K₁) (_ : Module.Finite K K₁) (φ₁ : A₁ →+* K₁),
      φ₁.comp (algebraMap A A₁) = (algebraMap K K₁).comp φ := by
  letI : Algebra A K := φ.toAlgebra
  let b := Module.Free.chooseBasis A A₁
  let b' := Algebra.TensorProduct.basis K b
  haveI : Nonempty (Module.Free.ChooseBasisIndex A A₁) := b.index_nonempty
  obtain ⟨i₀⟩ := (inferInstance : Nonempty (Module.Free.ChooseBasisIndex A A₁))
  haveI : Nontrivial (K ⊗[A] A₁) := ⟨⟨b' i₀, 0, b'.ne_zero i₀⟩⟩
  obtain ⟨M, hM⟩ := Ideal.exists_maximal (K ⊗[A] A₁)
  letI : Field (K ⊗[A] A₁ ⧸ M) := Ideal.Quotient.field M
  haveI : Module.Finite K (K ⊗[A] A₁ ⧸ M) :=
    Module.Finite.of_surjective (Ideal.Quotient.mkₐ K M).toLinearMap
      (Ideal.Quotient.mkₐ_surjective K M)
  refine ⟨K ⊗[A] A₁ ⧸ M, inferInstance, inferInstance, inferInstance,
    (Ideal.Quotient.mk M).comp Algebra.TensorProduct.includeRight.toRingHom, ?_⟩
  refine RingHom.ext fun r ↦ ?_
  change Ideal.Quotient.mk M ((1 : K) ⊗ₜ[A] algebraMap A A₁ r) =
    Ideal.Quotient.mk M (algebraMap K (K ⊗[A] A₁) (φ r))
  congr 1
  rw [Algebra.TensorProduct.algebraMap_apply, ← Algebra.TensorProduct.algebraMap_apply']
  rfl

end WeilConjectures.PoincareDuality.AcycLocal
end

end
