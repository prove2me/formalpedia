-- Prove2me | Definitions.hex_6c.hex_62.Def_WeilConjectures_PoincareDuality_ShriekGenTransport
-- name    : WeilConjectures_PoincareDuality_ShriekGenTransport
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-03T17:26:42.558887+00:00
-- url     : https://prove2.me/theorems/6c6212d4-74e0-5a84-9c6d-28354e28c078
-- title:
--   Generator sheaves under étale maps
-- statement:
--   Isomorphic étale objects have isomorphic generator sheaves (`genHomOfIso`), and the generator sheaf of a composite is the extension by zero of a generator sheaf (`genShriekIso`).
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_d3.hex_cf.Def_WeilConjectures_Etale_TraceFlatShriekFiniteIso
import Definitions.hex_4c.hex_39.Def_WeilConjectures_PoincareDuality_FiniteEtalePush

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Generator sheaves under étale maps -/

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry FiniteFields.Etale Opposite

namespace WeilConjectures.PoincareDuality

open WeilConjectures.Etale WeilConjectures.Etale.TorsionColim

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

lemma genHomOf_id {U : Scheme.{0}} (N : ℕ) (A : U.Etale) : genHomOf N (𝟙 A) = 𝟙 _ := by
  apply hom_ext_eSec
  rw [genHomOf_app_eSec]
  simp

/-- Isomorphic étale objects have isomorphic generator sheaves. -/
def genHomOfIso {U : Scheme.{0}} (N : ℕ) {A B : U.Etale} (e : A ≅ B) :
    genSheaf A N ≅ genSheaf B N where
  hom := genHomOf N e.hom
  inv := genHomOf N e.inv
  hom_inv_id := by rw [genHomOf_comp, e.hom_inv_id, genHomOf_id]
  inv_hom_id := by rw [genHomOf_comp, e.inv_hom_id, genHomOf_id]

section GenNat

variable {U V : Scheme.{0}} (g : V ⟶ U) [AlgebraicGeometry.Etale g] (N : ℕ)

/-- The generator sheaf of `g ∘ A` is `g_!` of that of `A`. -/
def genShriekIso (A : V.Etale) :
    genSheaf ((etaleMap g).obj A) N ≅ (shriek g).obj (genSheaf A N) :=
  (shriekCompIso A.hom g).app (const A.left (zmodAb N))

end GenNat

section Decomp

variable (ℓ : ℕ) [Fact ℓ.Prime]

/-- The étale object `W ⟶ V₁`. -/
abbrev overObj {V₁ W : Scheme.{0}} (h : W ⟶ V₁) [AlgebraicGeometry.Etale h] : V₁.Etale :=
  MorphismProperty.Over.mk ⊤ h ‹_›

/-- The morphism from `overObj h` to the terminal object. -/
abbrev overObjHom {V₁ W : Scheme.{0}} (h : W ⟶ V₁) [AlgebraicGeometry.Etale h] :
    overObj h ⟶ termObj V₁ :=
  MorphismProperty.Over.homMk h (Category.comp_id h) trivial

/-- The terminal object pushed along `g` is the étale object `g`. -/
def termIso {U V₁ : Scheme.{0}} (g : V₁ ⟶ U) [AlgebraicGeometry.Etale g] :
    (etaleMap g).obj (termObj V₁) ≅ shriekGenObj g :=
  MorphismProperty.Over.isoMk (Iso.refl _) (by simp [termObj]; rfl)

end Decomp

end WeilConjectures.PoincareDuality


