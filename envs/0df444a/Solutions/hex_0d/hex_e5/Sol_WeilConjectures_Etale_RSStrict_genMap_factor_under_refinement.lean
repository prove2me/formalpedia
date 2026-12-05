-- Prove2me | solution 1 for WeilConjectures.Etale.RSStrict.genMap_factor_under_refinement
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T18:04:48.526151+00:00
-- url     : https://prove2.me/submissions/f6dfe000-c446-4f96-aa06-00119192f5dd

import Mathlib
import Definitions.hex_39.hex_3c.Def_WeilConjectures_PoincareDuality_FundCurve

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.RSStrict.genMap_factor_under_refinement`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry FiniteFields.Etale Opposite

namespace WeilConjectures.PoincareDuality

open WeilConjectures.Etale WeilConjectures.Etale.TorsionColim

set_option backward.isDefEq.respectTransparency.types false

variable (ℓ : ℕ) [Fact ℓ.Prime]

attribute [local instance] WeilConjectures.PoincareDuality.finite_Lam

section Sigma

variable {U V : Scheme.{0}} (j : V ⟶ U) [Etale j] (ν : ℕ) {n : ℕ} (Wk : Fin n → Scheme.{0})
  (hk : ∀ k, Wk k ⟶ V) [∀ k, Etale (hk k)]

lemma shriekGenMap_eq (W : Scheme.{0}) (h : W ⟶ V) [Etale h] :
    shriekGenMap ℓ j h ν = (shriekGenIso ℓ (h ≫ j) ν).hom ≫
      genHomOf (ℓ ^ (ν + 1)) (shriekGenObjHom j h) ≫ (shriekGenIso ℓ j ν).inv := rfl

end Sigma

end WeilConjectures.PoincareDuality
end

end

section

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry FiniteFields.Etale

namespace WeilConjectures.PoincareDuality

open WeilConjectures.Etale WeilConjectures.Etale.TorsionColim

set_option backward.isDefEq.respectTransparency.types false

variable (ℓ : ℕ) [Fact ℓ.Prime]

section FundCurve

variable {K : Type} [Field K] [IsAlgClosed K] {Xb Zc : Scheme.{0}} (g : Xb ⟶ Spec (.of K))
  (i : Zc ⟶ Xb) [IsClosedImmersion i] [IsProper g]

section Functoriality

set_option backward.isDefEq.respectTransparency false

variable {U V V₁ W : Scheme.{0}} (j : V ⟶ U) [AlgebraicGeometry.Etale j] (h₁ : V₁ ⟶ V)
  [AlgebraicGeometry.Etale h₁] (h₂ : W ⟶ V₁) [AlgebraicGeometry.Etale h₂] (ν : ℕ)

theorem shriekGenMap_comp_eq :
    shriekGenMap ℓ j (h₂ ≫ h₁) ν =
      reassocMap ℓ j h₁ h₂ ν ≫ shriekGenMap ℓ (h₁ ≫ j) h₂ ν ≫ shriekGenMap ℓ j h₁ ν := by
  have key : genHomOf (ℓ ^ (ν + 1)) (reassocObjHom j h₁ h₂) ≫
      genHomOf (ℓ ^ (ν + 1)) (shriekGenObjHom (h₁ ≫ j) h₂) ≫
        genHomOf (ℓ ^ (ν + 1)) (shriekGenObjHom j h₁) =
      genHomOf (ℓ ^ (ν + 1)) (shriekGenObjHom j (h₂ ≫ h₁)) := by
    rw [genHomOf_comp, genHomOf_comp]
    congr 1
  rw [reassocMap, shriekGenMap_eq, shriekGenMap_eq, shriekGenMap_eq]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  rw [reassoc_of% key]

end Functoriality

end FundCurve

end WeilConjectures.PoincareDuality
end

end

section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry FiniteFields.Etale Opposite
open WeilConjectures.Etale WeilConjectures.Etale.ShStalk
open WeilConjectures.PoincareDuality
open WeilConjectures.P1Proper.ElemFib

namespace WeilConjectures.Etale.RSStrict

/-- Generator maps factor through refinements -/
theorem _root_.solution (ℓ : ℕ) [Fact ℓ.Prime]
    {W X U V : Scheme.{0}} (J : X ⟶ W) [Etale J]
    (j : U ⟶ X) [Etale j] (j' : V ⟶ X) [Etale j']
    (k : V ⟶ U) (hk : k ≫ j = j') (ν : ℕ) :
    ∃ f : shriekGen ℓ (j' ≫ J) ν ⟶ shriekGen ℓ (j ≫ J) ν,
      f ≫ shriekGenMap ℓ J j ν = shriekGenMap ℓ J j' ν := by
  subst j'
  have : Etale k := Etale.of_comp (f := k) j
  refine ⟨reassocMap ℓ J j k ν ≫ shriekGenMap ℓ (j ≫ J) k ν, ?_⟩
  exact (Category.assoc _ _ _).trans (shriekGenMap_comp_eq ℓ J j k ν).symm

end WeilConjectures.Etale.RSStrict
end

end
