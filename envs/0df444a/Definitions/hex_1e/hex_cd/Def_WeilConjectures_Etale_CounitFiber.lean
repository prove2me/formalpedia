-- Prove2me | Definitions.hex_1e.hex_cd.Def_WeilConjectures_Etale_CounitFiber
-- name    : WeilConjectures_Etale_CounitFiber
-- status  : Definition
-- author  : @Idealson
-- created : 2026-11-26T05:36:48.748873+00:00
-- url     : https://prove2.me/theorems/1ecd1e0b-53fe-4d25-be11-f4e4a77dfbd6
-- title:
--   Conjugate of a natural transformation against a counit
-- statement:
--   Let $L\dashv R$ with $L\colon C\to D$, $L_1\dashv R_1$ with $L_1\colon D\to A$, and $L_2\dashv R_2$ with $L_2\colon C\to A$ be adjunctions, and let $\alpha\colon R_1R\to R_2$ be a natural transformation. Let $e\colon L_2\to L_1L$ be the conjugate of $\alpha$.
--
--   Then for every object $G$ of $D$, the composite of $e_{RG}$ with $L_1(\varepsilon_G)$, where $\varepsilon$ is the counit of $L\dashv R$, is the transpose under $L_2\dashv R_2$ of $R(\eta^1_G)$ followed by $\alpha_{L_1G}$, where $\eta^1$ is the unit of $L_1\dashv R_1$.
--
--   This is a formal statement about adjunctions.
-- source:
--   Conjugates (mates) of natural transformations: Mathlib, `CategoryTheory.conjugateEquiv` (`Mathlib/CategoryTheory/Adjunction/Mates.lean`). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Conjugate of a natural transformation against a counit -/

open CategoryTheory

namespace WeilConjectures.Etale

variable {C D A : Type*} [Category* C] [Category* D] [Category* A]
  {L : C ⥤ D} {R : D ⥤ C} (adj : L ⊣ R) {L₁ : D ⥤ A} {R₁ : A ⥤ D} (adj₁ : L₁ ⊣ R₁)
  {L₂ : C ⥤ A} {R₂ : A ⥤ C} (adj₂ : L₂ ⊣ R₂) (α : R₁ ⋙ R ⟶ R₂)

set_option backward.isDefEq.respectTransparency.types false in

theorem conjugate_app_comp_map_counit (G : D) :
    ((conjugateEquiv (adj.comp adj₁) adj₂).symm α).app (R.obj G) ≫ L₁.map (adj.counit.app G) =
      (adj₂.homEquiv _ _).symm (R.map (adj₁.unit.app G) ≫ α.app (L₁.obj G)) := by
  rw [Equiv.eq_symm_apply, Adjunction.homEquiv_unit, Functor.map_comp, ← Category.assoc]
  have key := (unit_conjugateEquiv_symm (adj.comp adj₁) adj₂ α (R.obj G)).symm
  simp only [Functor.id_obj] at key ⊢
  rw [key]
  change ((adj.comp adj₁).unit.app (R.obj G) ≫ α.app (L₁.obj (L.obj (R.obj G)))) ≫
    R₂.map (L₁.map (adj.counit.app G)) = _
  rw [Category.assoc]
  have hα : α.app (L₁.obj (L.obj (R.obj G))) ≫ R₂.map (L₁.map (adj.counit.app G)) =
      R.map (R₁.map (L₁.map (adj.counit.app G))) ≫ α.app (L₁.obj G) :=
    (α.naturality (L₁.map (adj.counit.app G))).symm
  have hη : adj₁.unit.app (L.obj (R.obj G)) ≫ R₁.map (L₁.map (adj.counit.app G)) =
      adj.counit.app G ≫ adj₁.unit.app G :=
    (adj₁.unit.naturality (adj.counit.app G)).symm
  rw [hα, Adjunction.comp_unit_app, Category.assoc, ← Category.assoc (R.map _),
    ← Functor.map_comp, hη, Functor.map_comp, ← Category.assoc, ← Category.assoc,
    Adjunction.right_triangle_components]
  exact congrArg (· ≫ α.app (L₁.obj G)) (Category.id_comp _)

end WeilConjectures.Etale


