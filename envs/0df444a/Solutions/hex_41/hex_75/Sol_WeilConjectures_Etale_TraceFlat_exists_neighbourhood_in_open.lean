-- Prove2me | solution 1 for WeilConjectures.Etale.TraceFlat.exists_neighbourhood_in_open
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-01T22:20:36.885091+00:00
-- url     : https://prove2.me/submissions/322760cb-34dd-4a56-a4fa-adf00ca1b86a

import Mathlib
import Definitions.hex_a0.hex_d2.Def_WeilConjectures_Etale_LocallyConstantFunctionsComplement

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.TraceFlat.exists_neighbourhood_in_open`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale Opposite

namespace WeilConjectures.Etale.TraceFlat

variable {U P : Scheme.{0}} (j : U ⟶ P) [IsOpenImmersion j]

set_option backward.isDefEq.respectTransparency.types false in

/-- Étale neighbourhoods of a point of an open can be shrunk into it -/
theorem _root_.solution {K : Type} [Field K] [IsSepClosed K]
    (t : Spec (.of K) ⟶ P) (ht : t default ∈ Set.range j)
    (W : P.Etale) (w : (Scheme.pointSmallEtale t).fiber.obj W) :
    ∃ (W' : P.Etale) (k : W' ⟶ W) (w' : (Scheme.pointSmallEtale t).fiber.obj W'),
      (Scheme.pointSmallEtale t).fiber.map k w' = w ∧
      Set.range W'.hom ⊆ Set.range j := by
  let O := W.hom ⁻¹ᵁ j.opensRange
  let W' := LocConstU.openObj (U := W) O
  let k : W' ⟶ W := LocConstU.openHom O
  let w₀ : Spec (.of K) ⟶ W.left := w.left
  have hw₀ : w₀ ≫ W.hom = t := Over.w w
  have hl : Set.range w₀ ⊆ Set.range O.ι := by
    rintro _ ⟨a, rfl⟩
    rw [Scheme.Opens.range_ι]
    change W.hom (w₀ a) ∈ Set.range j
    rw [← Scheme.Hom.comp_apply, hw₀, Subsingleton.elim a default]
    exact ht
  let w₁ := IsOpenImmersion.lift O.ι w₀ hl
  have hw₁ : w₁ ≫ O.ι = w₀ := IsOpenImmersion.lift_fac _ _ _
  have hw' : w₁ ≫ W'.hom = t :=
    (Category.assoc w₁ O.ι W.hom).symm.trans
      ((congrArg (fun m ↦ m ≫ W.hom) hw₁).trans hw₀)
  refine ⟨W', k, Over.homMk w₁ hw', Over.OverMorphism.ext hw₁, ?_⟩
  rintro _ ⟨y, rfl⟩
  change W.hom (O.ι y) ∈ Set.range j
  exact y.property

variable {Y : Scheme.{0}}
  (p : P ⟶ Y)
  [IsFinite p]
  {K : Type}
  [Field K]
  [IsAlgClosed K]
  (F : SmallEtaleAbelianSheaf Y)


end WeilConjectures.Etale.TraceFlat
end

end
