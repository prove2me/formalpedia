-- Prove2me | Definitions.hex_74.hex_0d.Def_WeilConjectures_Etale_FreeSheaf
-- name    : WeilConjectures_Etale_FreeSheaf
-- status  : Definition
-- author  : @Idealson
-- created : 2026-11-26T07:16:18.235067+00:00
-- url     : https://prove2.me/theorems/740d9984-aa41-5e25-9c54-0411c18da2ea
-- title:
--   Free abelian sheaf on an object of a site
-- statement:
--   Let $(C,J)$ be a site whose morphism sets lie in universe $u$, with abelian sheaves valued in abelian groups of universe $u+1$, and assume sheafification exists. Let $U$ be an object of $C$.
--
--   - The **free presheaf** is $V\mapsto\mathbb Z[\operatorname{Hom}(V,U)]$ (lifted to universe $u+1$); the **free abelian sheaf** $\mathbb Z[U]$ is its sheafification.
--   - For every abelian sheaf $F$ there is a bijection $\operatorname{Hom}(\mathbb Z[U],F)\simeq F(U)$, obtained from sheafification and from the free abelian group adjunction; it is compatible with post-composition by a morphism $F\to G$.
--   - Consequently $\operatorname{Ext}^0(\mathbb Z[U],F)\simeq F(U)$, compatibly with post-composition.
--
--   The bijections are bijections of sets; additivity is not stated here.
-- source:
--   Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Definition 18.4 (tag 03OO) and Lemma 18.3 (tag 03ON), p. 19; Stacks Project, chapter Modules on Sites, Definition 5.1 (tag 03AA), p. 5. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Free abelian sheaf on an object of a site -/

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite Abelian

namespace WeilConjectures.Etale

universe u

variable {C : Type (u + 1)} [Category.{u} C] (J : GrothendieckTopology C)
  [HasSheafify J Ab.{u + 1}]

/-- The free abelian presheaf on an object `U`: `V ↦ ℤ[Hom(V, U)]`. -/
def freePresheaf (U : C) : Cᵒᵖ ⥤ Ab.{u + 1} :=
  uliftYoneda.{u + 1}.obj U ⋙ AddCommGrpCat.free

/-- The free abelian sheaf on an object `U`: the sheafification of the free abelian presheaf. -/
def freeSheaf (U : C) : Sheaf J Ab.{u + 1} :=
  (presheafToSheaf J Ab.{u + 1}).obj (freePresheaf U)

/-- Morphisms from the free abelian sheaf to a sheaf `F` correspond to morphisms of presheaves from the free abelian presheaf to `F`. -/
def homFreeEquiv₁ (U : C) (F : Sheaf J Ab.{u + 1}) :
    (freeSheaf J U ⟶ F) ≃ (freePresheaf U ⟶ F.obj) :=
  (sheafificationAdjunction J Ab.{u + 1}).homEquiv _ F

/-- Morphisms from the free abelian presheaf on `U` to `F` correspond to morphisms from the presheaf of sets represented by `U` to `F`. -/
def homFreeEquiv₂ (U : C) (F : Cᵒᵖ ⥤ Ab.{u + 1}) :
    (freePresheaf U ⟶ F) ≃ (uliftYoneda.{u + 1}.obj U ⟶ F ⋙ forget Ab.{u + 1}) :=
  ((AddCommGrpCat.adj.{u + 1}).whiskerRight Cᵒᵖ).homEquiv _ F

/-- Morphisms from the free abelian sheaf on `U` to `F` correspond to sections of `F` over `U`. -/
def homFreeSheafEquiv (U : C) (F : Sheaf J Ab.{u + 1}) :
    (freeSheaf J U ⟶ F) ≃ ToType (F.obj.obj (op U)) :=
  (homFreeEquiv₁ J U F).trans ((homFreeEquiv₂ U F.obj).trans uliftYonedaEquiv)

lemma homFreeEquiv₁_comp {U : C} {F G : Sheaf J Ab.{u + 1}} (α : freeSheaf J U ⟶ F)
    (φ : F ⟶ G) : homFreeEquiv₁ J U G (α ≫ φ) = homFreeEquiv₁ J U F α ≫ φ.hom :=
  Adjunction.homEquiv_naturality_right _ _ _

lemma homFreeEquiv₂_comp {U : C} {F G : Cᵒᵖ ⥤ Ab.{u + 1}} (α : freePresheaf U ⟶ F)
    (φ : F ⟶ G) :
    homFreeEquiv₂ U G (α ≫ φ) = homFreeEquiv₂ U F α ≫ Functor.whiskerRight φ (forget Ab) :=
  Adjunction.homEquiv_naturality_right _ _ _

lemma homFreeSheafEquiv_comp {U : C} {F G : Sheaf J Ab.{u + 1}} (α : freeSheaf J U ⟶ F)
    (φ : F ⟶ G) :
    homFreeSheafEquiv J U G (α ≫ φ) = φ.hom.app (op U) (homFreeSheafEquiv J U F α) := by
  simp only [homFreeSheafEquiv, Equiv.trans_apply, homFreeEquiv₁_comp, homFreeEquiv₂_comp,
    uliftYonedaEquiv_comp]
  rfl

variable [HasExt.{u + 1} (Sheaf J Ab.{u + 1})]

/-- `Ext` of degree 0 from the free abelian sheaf on `U` to `F` corresponds to the sections of `F` over `U`. -/
def extFreeZeroEquiv (U : C) (F : Sheaf J Ab.{u + 1}) :
    Ext (freeSheaf J U) F 0 ≃ ToType (F.obj.obj (op U)) :=
  Ext.homEquiv₀.trans (homFreeSheafEquiv J U F)

lemma extFreeZeroEquiv_comp {U : C} {F G : Sheaf J Ab.{u + 1}} (x : Ext (freeSheaf J U) F 0)
    (φ : F ⟶ G) :
    extFreeZeroEquiv J U G (x.comp (Ext.mk₀ φ) (add_zero 0)) =
      φ.hom.app (op U) (extFreeZeroEquiv J U F x) := by
  obtain ⟨α, rfl⟩ := (Ext.mk₀_bijective _ _).2 x
  have h₀ : ∀ {A B : Sheaf J Ab.{u + 1}} (f : A ⟶ B), Ext.homEquiv₀ (Ext.mk₀ f) = f :=
    fun f ↦ Ext.homEquiv₀.apply_symm_apply f
  simp only [extFreeZeroEquiv, Equiv.trans_apply, Ext.mk₀_comp_mk₀, h₀]
  exact homFreeSheafEquiv_comp J α φ

end WeilConjectures.Etale


