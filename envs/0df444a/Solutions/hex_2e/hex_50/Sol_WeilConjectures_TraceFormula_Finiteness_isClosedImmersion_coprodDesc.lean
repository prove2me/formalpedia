-- Prove2me | solution 1 for WeilConjectures.TraceFormula.Finiteness.isClosedImmersion_coprodDesc
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-11-30T14:52:06.886969+00:00
-- url     : https://prove2.me/submissions/205323b8-b196-411f-b007-4a67a8c5db94

import Mathlib.AlgebraicGeometry.Morphisms.Etale
import Mathlib.AlgebraicGeometry.Morphisms.Finite
import Mathlib.AlgebraicGeometry.Morphisms.SurjectiveOnStalks
import Definitions.hex_48.hex_de.Def_WeilConjectures_TraceFormula_FinitenessStratCoprod

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.TraceFormula.Finiteness.isClosedImmersion_coprodDesc`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace WeilConjectures.TraceFormula.Finiteness

universe u

variable {X Y S : Scheme.{u}}

/-- Two closed immersions with disjoint images give a closed immersion of the disjoint union -/
theorem _root_.solution (f : X ⟶ S) (g : Y ⟶ S) [IsClosedImmersion f]
    [IsClosedImmersion g] (hfg : Disjoint (Set.range f) (Set.range g)) :
    IsClosedImmersion (coprod.desc f g) := by
  have hs : SurjectiveOnStalks (coprod.desc f g) :=
    coprodDesc_of_isZariskiLocalAtSource @SurjectiveOnStalks f g inferInstance inferInstance
  have hinl : ∀ x, (coprod.desc f g) ((coprod.inl : X ⟶ X ⨿ Y) x) = f x := fun x ↦ by
    rw [← Scheme.Hom.comp_apply, coprod.inl_desc]
  have hinr : ∀ y, (coprod.desc f g) ((coprod.inr : Y ⟶ X ⨿ Y) y) = g y := fun y ↦ by
    rw [← Scheme.Hom.comp_apply, coprod.inr_desc]
  have hinj : Function.Injective (coprod.desc f g) := by
    intro a b hab
    obtain ⟨a, rfl⟩ := (coprodMk X Y).surjective a
    obtain ⟨b, rfl⟩ := (coprodMk X Y).surjective b
    rcases a with x | y <;> rcases b with x' | y' <;>
      simp only [coprodMk_inl, coprodMk_inr, hinl, hinr] at hab ⊢
    · rw [f.isClosedEmbedding.injective hab]
    · exact absurd hab (Set.disjoint_iff_forall_ne.mp hfg ⟨x, rfl⟩ ⟨y', rfl⟩)
    · exact absurd hab.symm (Set.disjoint_iff_forall_ne.mp hfg ⟨x', rfl⟩ ⟨y, rfl⟩)
    · rw [g.isClosedEmbedding.injective hab]
  have : Mono (coprod.desc f g) := SurjectiveOnStalks.mono_of_injective hinj
  exact (IsClosedImmersion.iff_isFinite_and_mono _).mpr ⟨inferInstance, this⟩

end WeilConjectures.TraceFormula.Finiteness
end

end
