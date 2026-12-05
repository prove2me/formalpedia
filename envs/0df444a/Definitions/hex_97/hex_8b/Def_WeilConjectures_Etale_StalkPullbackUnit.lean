-- Prove2me | Definitions.hex_97.hex_8b.Def_WeilConjectures_Etale_StalkPullbackUnit
-- name    : WeilConjectures_Etale_StalkPullbackUnit
-- status  : Definition
-- author  : @Idealson
-- created : 2026-11-26T07:16:48.906986+00:00
-- url     : https://prove2.me/theorems/978bf07b-ca2d-5e1d-9b41-db15365b8b5b
-- title:
--   The stalk isomorphism of an inverse image on germs
-- statement:
--   Let $f\colon Y\to X$ be a morphism of schemes, $s$ a geometric point of $Y$ (the spectrum of a separably closed field) and $F$ an abelian étale sheaf on $X$. The isomorphism $F_{f\circ s}\cong(f^*F)_s$ is described on germs: the germ at $(V,x)$ of a section of $F$ over an étale $X$-scheme $V$ is sent to the germ, at the corresponding point of $V\times_XY$, of the image of that section under the unit $F\to f_*f^*F$.
--
--   The bundle contains this statement, its abstract form for a point of a site and a continuous, representably flat, cover-preserving functor, and the description of the maps of skyscraper sheaves on their components. All three are technical lemmas used to compute with stalks.
-- source:
--   No published statement; the isomorphism is the one of Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Lemma 36.2 (tag 03Q1), p. 48. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Mathlib.Algebra.Category.Grp.AB
import Mathlib.Algebra.Homology.DerivedCategory.Ext.Basic
import Mathlib.AlgebraicGeometry.Sites.Proetale
import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Sheaf
import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.HasExt
import Mathlib.CategoryTheory.Adjunction.CompositionIso
import Mathlib.CategoryTheory.Sites.Pullback
import Mathlib.CategoryTheory.Sites.SheafCohomology.Basic
import Definitions.hex_28.hex_e5.Def_FiniteFields_Etale_Cohomology
import Definitions.hex_6f.hex_e5.Def_FiniteFields_Etale_Functoriality
import Definitions.hex_1b.hex_7c.Def_FiniteFields_Etale_Sites
import Definitions.hex_b7.hex_d8.Def_WeilConjectures_Etale_ClosedComplement
import Definitions.hex_10.hex_11.Def_WeilConjectures_Etale_ClosedLift
import Definitions.hex_b8.hex_0d.Def_WeilConjectures_Etale_ClosedLiftEq
import Definitions.hex_3e.hex_a6.Def_WeilConjectures_Etale_ClosedPushforward
import Definitions.hex_1e.hex_cd.Def_WeilConjectures_Etale_CounitFiber
import Definitions.hex_0c.hex_a3.Def_WeilConjectures_Etale_LowerShriek
import Definitions.hex_b7.hex_e8.Def_WeilConjectures_Etale_OpenClosedPoints
import Definitions.hex_fc.hex_44.Def_WeilConjectures_Etale_OpenImmersion
import Definitions.hex_17.hex_09.Def_WeilConjectures_Etale_PointUlift
import Definitions.hex_8d.hex_ef.Def_WeilConjectures_Etale_SmallEtaleInstances
import Definitions.hex_26.hex_ed.Def_WeilConjectures_Etale_StalkPullback
import Definitions.hex_70.hex_aa.Def_WeilConjectures_Etale_StandardEtaleLift

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # The stalk isomorphism of an inverse image on germs -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale Opposite

namespace WeilConjectures.Etale

universe u

section General

open GrothendieckTopology

lemma skyscraperSheafFunctor_map_π {E : Type*} [Category* E] {L : GrothendieckTopology E}
    (Ψ : Point.{u} L) {A : Type*} [Category* A] [HasProducts.{u} A] {M N : A} (h : M ⟶ N)
    (X : E) (x : Ψ.fiber.obj X) :
    (Ψ.skyscraperSheafFunctor.map h).hom.app (op X) ≫ Pi.π _ x = Pi.π _ x ≫ h :=
  Pi.map_π (fun _ ↦ h) x

variable {C D : Type*} [Category* C] [Category* D] {K : GrothendieckTopology D}
  (Φ : Point.{u} K) (F : C ⥤ D) [RepresentablyFlat F] {J : GrothendieckTopology C}
  (hF : CoverPreserving J K F) [InitiallySmall.{u} (F ⋙ Φ.fiber).Elements]
  (A : Type*) [Category A] [HasProducts.{u} A] [HasColimitsOfSize.{u, u} A]
  [Functor.IsContinuous F J K] [(F.sheafPushforwardContinuous A J K).IsRightAdjoint]

set_option backward.isDefEq.respectTransparency.types false in

lemma toPresheafFiber_sheafFiberComapIso_hom (G : Sheaf J A) (X : C)
    (x : (Φ.comap F hF).fiber.obj X) :
    (Φ.comap F hF).toPresheafFiber X x G.obj ≫ (Φ.sheafFiberComapIso F hF A).hom.app G =
      ((F.sheafAdjunctionContinuous A J K).unit.app G).hom.app (op X) ≫
        Φ.toPresheafFiber (F.obj X) x ((F.sheafPullback A J K).obj G).obj := by
  have key := unit_conjugateEquiv_symm
    ((F.sheafAdjunctionContinuous A J K).comp Φ.skyscraperSheafAdjunction)
    (Φ.comap F hF).skyscraperSheafAdjunction
    (Φ.skyscraperSheafFunctorCompSheafPushforwardContinuous F hF A).hom G
  have key' := congrArg (fun φ ↦ φ.hom.app (op X) ≫ Pi.π _ x) key
  simp only [Adjunction.comp_unit_app] at key'
  have h1 := unit_hom_app_π Φ ((F.sheafPullback A J K).obj G) (F.obj X) x
  have h2 := unit_hom_app_π (Φ.comap F hF) G X x
  rw [← h2]
  refine Eq.trans ?_ (Eq.trans key'.symm ?_)
  · exact (Category.assoc _ _ _).trans ((congrArg _
      (skyscraperSheafFunctor_map_π (Φ.comap F hF) _ X x).symm).trans (Category.assoc _ _ _).symm)
  · rw [← h1]
    simp only [Point.skyscraperSheafFunctorCompSheafPushforwardContinuous,
      ObjectProperty.FullSubcategory.comp_hom, NatTrans.comp_app, Iso.refl_hom, NatTrans.id_app,
      ObjectProperty.FullSubcategory.id_hom]
    erw [Category.comp_id]
    exact Category.assoc _ _ _

end General

section Etale

variable {X Y : Scheme.{u}} (f : Y ⟶ X) {Ω : Type u} [Field Ω] [IsSepClosed Ω]
  (s : Spec (.of Ω) ⟶ Y)

set_option backward.isDefEq.respectTransparency.types false

lemma toPresheafFiber_sheafFiberPullbackIso_hom (F : SmallEtaleAbelianSheaf X) (V : X.Etale)
    (x : (Scheme.pointSmallEtale (s ≫ f)).fiber.obj V) :
    (Scheme.pointSmallEtale (s ≫ f)).toPresheafFiber V x F.obj ≫
        (sheafFiberPullbackIso f s).hom.app F =
      ((smallEtalePullbackPushforwardAdjunction f).unit.app F).hom.app (op V) ≫
        (Scheme.pointSmallEtale s).toPresheafFiber ((smallEtaleBaseChange f).obj V)
          (fiberCompEquiv f s V x) ((smallEtalePullback f).obj F).obj := by
  simp only [sheafFiberPullbackIso, Iso.trans_hom, Iso.symm_hom, NatTrans.comp_app]
  have h1 : (Scheme.pointSmallEtale (s ≫ f)).toPresheafFiber V x F.obj ≫
      (sheafFiberIsoOfIso (pointSmallEtaleCompIso f s)).inv.app F =
      ((Scheme.pointSmallEtale s).comap (smallEtaleBaseChange f)
        (smallEtaleBaseChange_coverPreserving f)).toPresheafFiber V
          (fiberCompEquiv f s V x) F.obj := by
    change _ ≫ ((pointSmallEtaleCompIso f s).hom.presheafFiber).app F.obj = _
    exact GrothendieckTopology.Point.toPresheafFiber_presheafFiberDesc (A := Ab.{u + 1})
      (P := F.obj) _ _ _ V x
  exact (Category.assoc _ _ _).symm.trans ((congrArg (fun φ ↦ φ ≫ _) h1).trans
    (toPresheafFiber_sheafFiberComapIso_hom _ _ _ Ab.{u + 1} F V _))

end Etale

end WeilConjectures.Etale


