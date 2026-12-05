-- Prove2me | solution 1 for WeilConjectures.Etale.exists_algHom_of_section
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-01T22:21:04.623227+00:00
-- url     : https://prove2.me/submissions/f33a2a5c-490c-4148-bdde-210727513637

import Mathlib

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.exists_algHom_of_section`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false

noncomputable section

open CategoryTheory AlgebraicGeometry

namespace WeilConjectures.Etale

/-- A section of $\operatorname{Spec}A\to\operatorname{Spec}K$ is a $K$-point -/
theorem _root_.solution {K : Type} [Field K] {A : Type} [CommRing A] [Algebra K A]
    (x : Spec (.of K) ⟶ Spec (.of A))
    (hx : x ≫ Spec.map (CommRingCat.ofHom (algebraMap K A)) = 𝟙 _) :
    ∃ φ : A →ₐ[K] K, x = Spec.map (CommRingCat.ofHom φ.toRingHom) := by
  obtain ⟨f, rfl⟩ := Spec.map_surjective x
  have h : CommRingCat.ofHom (algebraMap K A) ≫ f = 𝟙 _ := by
    rw [← Spec.map_eq_id, Spec.map_comp, hx]
  refine ⟨{ f.hom with commutes' := fun r ↦ ?_ }, rfl⟩
  have hr := congrArg (fun g : CommRingCat.of K ⟶ CommRingCat.of K ↦ g.hom r) h
  simpa using hr

end WeilConjectures.Etale
end

end
