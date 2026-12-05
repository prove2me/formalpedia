-- Prove2me | solution 1 for WeilConjectures.Etale.Embed.nonempty_specPres
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T09:54:50.365286+00:00
-- url     : https://prove2.me/submissions/25a4990a-13ea-4e2e-a2f8-31bae7fd06d9

import Mathlib
import Definitions.hex_39.hex_10.Def_WeilConjectures_Etale_SubalgebraPushforwardEmbedding

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.Embed.nonempty_specPres`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale Opposite

namespace WeilConjectures.Etale.Embed

open HenselPair (specAlg)

universe u

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

section Iota

end Iota

variable {A : Type u} [CommRing A]

attribute [instance] SpecPres.ring SpecPres.alg SpecPres.etale

/-- Affine étale objects over $\operatorname{Spec}A$ are spectra of étale algebras -/
theorem _root_.solution (V : (Spec (CommRingCat.of A)).Etale) [IsAffine V.left] : Nonempty (SpecPres V) := by
  let e := V.left.isoSpec
  let φ : CommRingCat.of A ⟶ Γ(V.left, ⊤) := Spec.preimage (e.inv ≫ V.hom)
  have hφ : Spec.map φ = e.inv ≫ V.hom := Spec.map_preimage _
  let _ : Algebra A Γ(V.left, ⊤) := φ.hom.toAlgebra
  have hspec : specAlg A Γ(V.left, ⊤) = e.inv ≫ V.hom := hφ
  have : Algebra.Etale A Γ(V.left, ⊤) := by
    rw [← RingHom.etale_algebraMap]
    have : AlgebraicGeometry.Etale (Spec.map φ) := by rw [hφ]; infer_instance
    exact (HasRingHomProperty.Spec_iff (P := @AlgebraicGeometry.Etale)).mp this
  exact ⟨⟨Γ(V.left, ⊤), MorphismProperty.Over.isoMk e (by
    change e.hom ≫ specAlg A Γ(V.left, ⊤) = V.hom
    rw [hspec, Iso.hom_inv_id_assoc])⟩⟩

end WeilConjectures.Etale.Embed
end

end
