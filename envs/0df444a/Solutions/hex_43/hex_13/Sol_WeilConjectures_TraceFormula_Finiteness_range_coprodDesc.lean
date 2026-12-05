-- Prove2me | solution 1 for WeilConjectures.TraceFormula.Finiteness.range_coprodDesc
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-11-30T14:52:07.82066+00:00
-- url     : https://prove2.me/submissions/e15ebc6a-998f-4113-ba3d-3ef3848cccfc

import Mathlib.AlgebraicGeometry.Morphisms.Etale
import Mathlib.AlgebraicGeometry.Morphisms.Finite
import Mathlib.AlgebraicGeometry.Morphisms.SurjectiveOnStalks

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.TraceFormula.Finiteness.range_coprodDesc`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace WeilConjectures.TraceFormula.Finiteness

universe u

variable {X Y S : Scheme.{u}}

/-- The image of a map from a disjoint union of schemes is the union of the images -/
theorem _root_.solution (f : X ⟶ S) (g : Y ⟶ S) :
    Set.range (coprod.desc f g) = Set.range f ∪ Set.range g := by
  ext z
  constructor
  · rintro ⟨w, rfl⟩
    obtain ⟨w, rfl⟩ := (coprodMk X Y).surjective w
    rcases w with x | y
    · left
      refine ⟨x, ?_⟩
      rw [coprodMk_inl, ← Scheme.Hom.comp_apply, coprod.inl_desc]
    · right
      refine ⟨y, ?_⟩
      rw [coprodMk_inr, ← Scheme.Hom.comp_apply, coprod.inr_desc]
  · rintro (⟨x, rfl⟩ | ⟨y, rfl⟩)
    · exact ⟨(coprod.inl : X ⟶ X ⨿ Y) x, by rw [← Scheme.Hom.comp_apply, coprod.inl_desc]⟩
    · exact ⟨(coprod.inr : Y ⟶ X ⨿ Y) y, by rw [← Scheme.Hom.comp_apply, coprod.inr_desc]⟩

end WeilConjectures.TraceFormula.Finiteness
end

end
