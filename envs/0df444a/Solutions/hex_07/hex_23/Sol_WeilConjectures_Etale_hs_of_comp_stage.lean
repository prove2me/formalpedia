-- Prove2me | solution 1 for WeilConjectures.Etale.hs_of_comp_stage
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-01T22:21:37.152471+00:00
-- url     : https://prove2.me/submissions/2fa360c2-ce2d-4377-9e7e-2cfc2ff13343

import Mathlib

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.hs_of_comp_stage`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false

noncomputable section

open CategoryTheory AlgebraicGeometry

/-- Algebraicity over B implies algebraicity over an intermediate ring -/
theorem _root_.solution {B C O : Type} [CommRing B] [CommRing C] [CommRing O]
    (φ : B →+* C) (ψ : C →+* O) {Ω : Type} [Field Ω] (t : Spec (.of Ω) ⟶ Spec (.of O))
    (hs : ∀ y : Ω, ∃ p : Polynomial B,
      p.map (Spec.preimage (t ≫ Spec.map (CommRingCat.ofHom (ψ.comp φ)))).hom ≠ 0 ∧
        (p.map (Spec.preimage (t ≫ Spec.map (CommRingCat.ofHom (ψ.comp φ)))).hom).eval y = 0) :
    ∀ y : Ω, ∃ p : Polynomial C,
      p.map (Spec.preimage (t ≫ Spec.map (CommRingCat.ofHom ψ))).hom ≠ 0 ∧
        (p.map (Spec.preimage (t ≫ Spec.map (CommRingCat.ofHom ψ))).hom).eval y = 0 := by
  have key : Spec.preimage (t ≫ Spec.map (CommRingCat.ofHom (ψ.comp φ))) =
      CommRingCat.ofHom φ ≫ Spec.preimage (t ≫ Spec.map (CommRingCat.ofHom ψ)) := by
    apply Spec.map_injective
    rw [Spec.map_preimage, Spec.map_comp, Spec.map_preimage, Category.assoc, ← Spec.map_comp]
    rfl
  intro y
  obtain ⟨p, hp, hy⟩ := hs y
  refine ⟨p.map φ, ?_, ?_⟩ <;> rw [Polynomial.map_map] <;> rw [key] at hp hy
  · exact hp
  · exact hy
end

end
