-- Prove2me | Definitions.hex_ee.hex_83.Def_WeilConjectures_Etale_FunctorialitySections
-- name    : WeilConjectures_Etale_FunctorialitySections
-- status  : Definition
-- author  : @Idealson
-- created : 2026-11-30T14:56:07.0613+00:00
-- url     : https://prove2.me/theorems/ee839a75-73f2-57de-b071-e632f43f09a5
-- title:
--   Sections of pushforwards along identities and composites of morphisms of schemes
-- statement:
--   Explicit formulas, on sections over étale objects, for: composition of morphisms of abelian sheaves; the pushforward $f_*$ on morphisms and on restriction maps; the comparison isomorphisms $(fg)_*\cong g_*f_*$ (both directions) and the transport along an equality $g=g'$. These make the published (but private-based) site isomorphisms usable by public lemmas.
-- source:
--   Auxiliary material of this formalization (étale sheaves), with no single counterpart in the literature. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib.Algebra.Category.Grp.AB
import Mathlib.Algebra.Homology.DerivedCategory.Ext.Basic
import Mathlib.AlgebraicGeometry.Sites.Proetale
import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Sheaf
import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.HasExt
import Mathlib.CategoryTheory.Adjunction.CompositionIso
import Mathlib.CategoryTheory.Sites.Pullback
import Mathlib.CategoryTheory.Sites.SheafCohomology.Basic
import Definitions.hex_28.hex_e5.Def_FiniteFields_Etale_Cohomology
import Definitions.hex_5f.hex_cd.Def_FiniteFields_Etale_CohomologyComplement
import Definitions.hex_6f.hex_e5.Def_FiniteFields_Etale_Functoriality
import Definitions.hex_cf.hex_4b.Def_FiniteFields_Etale_FunctorialityIdentity
import Definitions.hex_1b.hex_7c.Def_FiniteFields_Etale_Sites
import Definitions.hex_28.hex_6e.Def_FiniteFields_Etale_SitesComplement
import Definitions.hex_8d.hex_ef.Def_WeilConjectures_Etale_SmallEtaleInstances

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Sections of pushforwards along identities and composites of morphisms of schemes -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale Opposite

namespace WeilConjectures.Etale

open private smallEtaleBaseChangeIdIso in FiniteFields.Etale.smallEtalePushforwardId
open private smallEtaleBaseChangeCompIso in FiniteFields.Etale.smallEtalePushforwardComp

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

universe u

theorem sheafHom_comp_app {X : Scheme.{u}} {A B C : SmallEtaleAbelianSheaf X} (α : A ⟶ B)
    (β : B ⟶ C) (V : (X.Etale)ᵒᵖ) : (α ≫ β).hom.app V = α.hom.app V ≫ β.hom.app V :=
  rfl

theorem smallEtalePushforward_map_app {X Y : Scheme.{u}} (f : X ⟶ Y)
    {A B : SmallEtaleAbelianSheaf X} (α : A ⟶ B) (V : Y.Etale) :
    ((smallEtalePushforward f).map α).hom.app (op V) =
      α.hom.app (op ((smallEtaleBaseChange f).obj V)) :=
  rfl

theorem smallEtalePushforward_obj_map {X Y : Scheme.{u}} (f : X ⟶ Y)
    (A : SmallEtaleAbelianSheaf X) {V W : Y.Etale} (a : V ⟶ W) :
    ((smallEtalePushforward f).obj A).obj.map a.op =
      A.obj.map ((smallEtaleBaseChange f).map a).op :=
  rfl

theorem smallEtalePushforwardComp_hom_app_app {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z)
    (G : SmallEtaleAbelianSheaf X) (V : Z.Etale) :
    ((smallEtalePushforwardComp f g).hom.app G).hom.app (op V) =
      G.obj.map (MorphismProperty.Over.homMk
        (pullback.lift (pullback.lift (pullback.fst V.hom (f ≫ g)) (pullback.snd V.hom (f ≫ g) ≫ f)
          (by rw [Category.assoc]; exact pullback.condition)) (pullback.snd V.hom (f ≫ g))
          (pullback.lift_snd _ _ _))
        (pullback.lift_snd _ _ _) trivial :
          (smallEtaleBaseChange (f ≫ g)).obj V ⟶
            (smallEtaleBaseChange f).obj ((smallEtaleBaseChange g).obj V)).op := by
  have hψ : (MorphismProperty.Over.homMk
        (pullback.lift (pullback.lift (pullback.fst V.hom (f ≫ g)) (pullback.snd V.hom (f ≫ g) ≫ f)
          (by rw [Category.assoc]; exact pullback.condition)) (pullback.snd V.hom (f ≫ g))
          (pullback.lift_snd _ _ _))
        (pullback.lift_snd _ _ _) trivial :
          (smallEtaleBaseChange (f ≫ g)).obj V ⟶
            (smallEtaleBaseChange f).obj ((smallEtaleBaseChange g).obj V)) =
      (smallEtaleBaseChangeCompIso f g).hom.app V := by
    apply MorphismProperty.Over.Hom.ext
    change _ = ((MorphismProperty.Over.pullbackComp (P := @AlgebraicGeometry.Etale) (Q := ⊤)
      f g).hom.app V).left
    apply pullback.hom_ext
    · apply pullback.hom_ext <;> simp [pullback.condition]
    · simp
  rw [hψ]
  simp [smallEtalePushforwardComp]

theorem smallEtalePushforwardComp_inv_app_app {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z)
    (G : SmallEtaleAbelianSheaf X) (V : Z.Etale) :
    ((smallEtalePushforwardComp f g).inv.app G).hom.app (op V) =
      G.obj.map (MorphismProperty.Over.homMk
        (pullback.lift (pullback.fst (pullback.snd V.hom g) f ≫ pullback.fst V.hom g)
          (pullback.snd (pullback.snd V.hom g) f)
          (by rw [Category.assoc, pullback.condition, ← Category.assoc, pullback.condition,
            Category.assoc]))
        (pullback.lift_snd _ _ _) trivial :
          (smallEtaleBaseChange f).obj ((smallEtaleBaseChange g).obj V) ⟶
            (smallEtaleBaseChange (f ≫ g)).obj V).op := by
  have hψ : (MorphismProperty.Over.homMk
        (pullback.lift (pullback.fst (pullback.snd V.hom g) f ≫ pullback.fst V.hom g)
          (pullback.snd (pullback.snd V.hom g) f)
          (by rw [Category.assoc, pullback.condition, ← Category.assoc, pullback.condition,
            Category.assoc]))
        (pullback.lift_snd _ _ _) trivial :
          (smallEtaleBaseChange f).obj ((smallEtaleBaseChange g).obj V) ⟶
            (smallEtaleBaseChange (f ≫ g)).obj V) =
      (smallEtaleBaseChangeCompIso f g).inv.app V := by
    apply MorphismProperty.Over.Hom.ext
    change _ = ((MorphismProperty.Over.pullbackComp (P := @AlgebraicGeometry.Etale) (Q := ⊤)
      f g).inv.app V).left
    apply pullback.hom_ext <;> simp
  rw [hψ]
  simp [smallEtalePushforwardComp]

theorem smallEtalePushforward_eqToHom_app_app {X Y : Scheme.{u}} {g g' : X ⟶ Y} (e : g = g')
    (G : SmallEtaleAbelianSheaf X) (V : Y.Etale) :
    ((eqToHom (congrArg smallEtalePushforward e)).app G).hom.app (op V) =
      G.obj.map (MorphismProperty.Over.homMk
        (pullback.lift (pullback.fst V.hom g') (pullback.snd V.hom g')
          (by rw [pullback.condition, e]))
        (pullback.lift_snd _ _ _) trivial :
          (smallEtaleBaseChange g').obj V ⟶ (smallEtaleBaseChange g).obj V).op := by
  subst e
  have h1 : (MorphismProperty.Over.homMk
        (pullback.lift (pullback.fst V.hom g) (pullback.snd V.hom g) (by rw [pullback.condition]))
        (pullback.lift_snd _ _ _) trivial :
          (smallEtaleBaseChange g).obj V ⟶ (smallEtaleBaseChange g).obj V) = 𝟙 _ := by
    apply MorphismProperty.Over.Hom.ext
    change _ = 𝟙 (pullback V.hom g)
    apply pullback.hom_ext <;> simp
  rw [h1]
  simp only [eqToHom_refl, NatTrans.id_app, op_id, CategoryTheory.Functor.map_id]
  rfl

end WeilConjectures.Etale


