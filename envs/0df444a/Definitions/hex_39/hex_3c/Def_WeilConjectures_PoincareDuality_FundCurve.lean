-- Prove2me | Definitions.hex_39.hex_3c.Def_WeilConjectures_PoincareDuality_FundCurve
-- name    : WeilConjectures_PoincareDuality_FundCurve
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-03T17:59:36.884298+00:00
-- url     : https://prove2.me/theorems/393ce257-ae39-55bf-8ab2-5f2b55eabcc8
-- title:
--   Generator sheaves along isomorphisms and composites
-- statement:
--   For étale $e$: the generator sheaf $e_!\Lambda_\nu$ of an isomorphism is the constant sheaf (`shriekGenConstIso`), and reassociation of composites (`reassocMap`).
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_a7.hex_79.Def_WeilConjectures_PoincareDuality_CurveDualityBoundaryOrders
import Definitions.hex_96.hex_15.Def_WeilConjectures_PoincareDuality_CurveDualityDegreeTwoProper
import Definitions.hex_c2.hex_c8.Def_WeilConjectures_PoincareDuality_CurveDualityTrace
import Definitions.hex_6c.hex_62.Def_WeilConjectures_PoincareDuality_ShriekGenTransport

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Generator sheaves along isomorphisms and composites -/

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry FiniteFields.Etale

namespace WeilConjectures.PoincareDuality

open WeilConjectures.Etale WeilConjectures.Etale.TorsionColim

set_option backward.isDefEq.respectTransparency.types false

variable (ℓ : ℕ) [Fact ℓ.Prime]

section FundCurve

variable {K : Type} [Field K] [IsAlgClosed K] {Xb Zc : Scheme.{0}} (g : Xb ⟶ Spec (.of K))
  (i : Zc ⟶ Xb) [IsClosedImmersion i] [IsProper g]

/-- An isomorphism `e`, as a morphism of étale objects to the identity. -/
abbrev isoObjHom {U V : Scheme.{0}} (e : V ⟶ U) [IsIso e] : shriekGenObj e ⟶ shriekGenObj (𝟙 U) :=
  MorphismProperty.Over.homMk e (by
    change e ≫ 𝟙 U = e
    rw [Category.comp_id]) trivial

/-- The inverse morphism of étale objects. -/
abbrev isoObjInv {U V : Scheme.{0}} (e : V ⟶ U) [IsIso e] : shriekGenObj (𝟙 U) ⟶ shriekGenObj e :=
  MorphismProperty.Over.homMk (asIso e).inv (by
    change (asIso e).inv ≫ e = 𝟙 U
    exact (asIso e).inv_hom_id) trivial

set_option backward.isDefEq.respectTransparency false in

/-- For an isomorphism `e`, the generator sheaf `e_! Λ_ν` is the constant sheaf. -/
def shriekGenConstIso {U V : Scheme.{0}} (e : V ⟶ U) [IsIso e] (ν : ℕ) :
    shriekGen ℓ e ν ≅ const U (zmodAb.{0} (ℓ ^ (ν + 1))) :=
  shriekGenIso ℓ e ν ≪≫
    { hom := genHomOf (ℓ ^ (ν + 1)) (isoObjHom e)
      inv := genHomOf (ℓ ^ (ν + 1)) (isoObjInv e)
      hom_inv_id := by
        rw [genHomOf_comp, show isoObjHom e ≫ isoObjInv e = 𝟙 _ from
          MorphismProperty.Over.Hom.ext (asIso e).hom_inv_id]
        exact genHomOf_id _ _
      inv_hom_id := by
        rw [genHomOf_comp, show isoObjInv e ≫ isoObjHom e = 𝟙 _ from
          MorphismProperty.Over.Hom.ext (asIso e).inv_hom_id]
        exact genHomOf_id _ _ } ≪≫
    (shriekIdIso U).app _

section Functoriality

set_option backward.isDefEq.respectTransparency false

variable {U V V₁ W : Scheme.{0}} (j : V ⟶ U) [AlgebraicGeometry.Etale j] (h₁ : V₁ ⟶ V)
  [AlgebraicGeometry.Etale h₁] (h₂ : W ⟶ V₁) [AlgebraicGeometry.Etale h₂] (ν : ℕ)

/-- Reassociation of a triple composite, as a morphism of étale objects. -/
abbrev reassocObjHom : shriekGenObj ((h₂ ≫ h₁) ≫ j) ⟶ shriekGenObj (h₂ ≫ h₁ ≫ j) :=
  MorphismProperty.Over.homMk (𝟙 W) (by
    change 𝟙 W ≫ (h₂ ≫ h₁ ≫ j) = (h₂ ≫ h₁) ≫ j
    rw [Category.id_comp, Category.assoc]) trivial

/-- The induced map of generator sheaves. -/
def reassocMap : shriekGen ℓ ((h₂ ≫ h₁) ≫ j) ν ⟶ shriekGen ℓ (h₂ ≫ h₁ ≫ j) ν :=
  (shriekGenIso ℓ ((h₂ ≫ h₁) ≫ j) ν).hom ≫ genHomOf (ℓ ^ (ν + 1)) (reassocObjHom j h₁ h₂) ≫
    (shriekGenIso ℓ (h₂ ≫ h₁ ≫ j) ν).inv

end Functoriality

end FundCurve

end WeilConjectures.PoincareDuality


