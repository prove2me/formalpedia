-- Prove2me | Definitions.hex_8c.hex_24.Def_WeilConjectures_HigherDirectImage_SpBasic
-- name    : WeilConjectures_HigherDirectImage_SpBasic
-- status  : Definition
-- author  : @Idealson
-- created : 2026-11-30T14:56:04.013624+00:00
-- url     : https://prove2.me/theorems/8c24a90e-d1d3-5af3-9521-14088fff595d
-- title:
--   Specialization maps between stalks of étale sheaves at geometric points
-- statement:
--   Let $s,t$ be geometric points of a scheme $S$ ($\Omega,\Omega'$ separably closed). A morphism of points $\alpha$ from $t$ to $s$ (Mathlib's points of the small étale site) induces, for an abelian sheaf $F$, the specialization map `sp α F`: $F_s\to F_t$, computed on germs. `pointHomOfFac`: a factorization $t=e\,s$ through $e:\operatorname{Spec}\Omega'\to\operatorname{Spec}\Omega$ gives such a morphism. `FiniteStalks F`: all stalks at geometric points are finite; `SpBijective F`: all specialization maps are bijective.
-- source:
--   Stacks Project, Tag 0GJ2 (specialization maps), as cited in the source file; not checked in the PDF in this pass. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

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
import Definitions.hex_5f.hex_cd.Def_FiniteFields_Etale_CohomologyComplement
import Definitions.hex_6f.hex_e5.Def_FiniteFields_Etale_Functoriality
import Definitions.hex_cf.hex_4b.Def_FiniteFields_Etale_FunctorialityIdentity
import Definitions.hex_1b.hex_7c.Def_FiniteFields_Etale_Sites
import Definitions.hex_28.hex_6e.Def_FiniteFields_Etale_SitesComplement
import Definitions.hex_b7.hex_d8.Def_WeilConjectures_Etale_ClosedComplement
import Definitions.hex_0c.hex_a3.Def_WeilConjectures_Etale_LowerShriek
import Definitions.hex_b7.hex_e8.Def_WeilConjectures_Etale_OpenClosedPoints
import Definitions.hex_fc.hex_44.Def_WeilConjectures_Etale_OpenImmersion
import Definitions.hex_17.hex_09.Def_WeilConjectures_Etale_PointUlift
import Definitions.hex_8d.hex_ef.Def_WeilConjectures_Etale_SmallEtaleInstances
import Definitions.hex_26.hex_ed.Def_WeilConjectures_Etale_StalkPullback

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Specialization maps between stalks of étale sheaves at geometric points -/

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry FiniteFields.Etale

namespace WeilConjectures.HigherDirectImage.Sp

open WeilConjectures.Etale

universe u

set_option backward.isDefEq.respectTransparency.types false

variable {S : Scheme.{u}}

section Sp

variable {Ω Ω' : Type u} [Field Ω] [IsSepClosed Ω] [Field Ω'] [IsSepClosed Ω']
  {s : Spec (.of Ω) ⟶ S} {t : Spec (.of Ω') ⟶ S}

/-- The specialization map `F_s ⟶ F_t` induced by a morphism of points. -/
abbrev sp (α : Scheme.pointSmallEtale t ⟶ Scheme.pointSmallEtale s)
    (F : SmallEtaleAbelianSheaf S) :
    (Scheme.pointSmallEtale s).sheafFiber.obj F ⟶ (Scheme.pointSmallEtale t).sheafFiber.obj F :=
  (GrothendieckTopology.Point.Hom.sheafFiber (A := Ab.{u + 1}) α).app F

lemma sp_germ (α : Scheme.pointSmallEtale t ⟶ Scheme.pointSmallEtale s)
    (F : SmallEtaleAbelianSheaf S) (V : S.Etale) (x : (Scheme.pointSmallEtale s).fiber.obj V) :
    (Scheme.pointSmallEtale s).toPresheafFiber V x F.obj ≫ sp α F =
      (Scheme.pointSmallEtale t).toPresheafFiber V (α.hom.app V x) F.obj :=
  (Scheme.pointSmallEtale s).toPresheafFiber_presheafFiberDesc (P := F.obj) _ _ V x

lemma sp_germ_apply (α : Scheme.pointSmallEtale t ⟶ Scheme.pointSmallEtale s)
    (F : SmallEtaleAbelianSheaf S) (V : S.Etale) (x : (Scheme.pointSmallEtale s).fiber.obj V)
    (σ : ToType (F.obj.obj (op V))) :
    sp α F ((Scheme.pointSmallEtale s).toPresheafFiber V x F.obj σ) =
      (Scheme.pointSmallEtale t).toPresheafFiber V (α.hom.app V x) F.obj σ :=
  ConcreteCategory.congr_hom (sp_germ α F V x) σ

end Sp

/-- All stalks of `F` at geometric points are finite. -/
def FiniteStalks (F : SmallEtaleAbelianSheaf S) : Prop :=
  ∀ (Ω : Type u) [Field Ω] [IsSepClosed Ω] (s : Spec (.of Ω) ⟶ S),
    Finite (ToType ((Scheme.pointSmallEtale s).sheafFiber.obj F))

/-- All specialization maps of `F` are bijective. -/
def SpBijective (F : SmallEtaleAbelianSheaf S) : Prop :=
  ∀ (Ω Ω' : Type u) [Field Ω] [IsSepClosed Ω] [Field Ω'] [IsSepClosed Ω']
    (s : Spec (.of Ω) ⟶ S) (t : Spec (.of Ω') ⟶ S)
    (α : Scheme.pointSmallEtale t ⟶ Scheme.pointSmallEtale s), Function.Bijective (sp α F)

section Fac

variable {Ω Ω' : Type u} [Field Ω] [IsSepClosed Ω] [Field Ω'] [IsSepClosed Ω']

/-- The morphism of points induced by a factorization `t = e ≫ s`. -/
def pointHomOfFac (s : Spec (.of Ω) ⟶ S) (e : Spec (.of Ω') ⟶ Spec (.of Ω))
    {t : Spec (.of Ω') ⟶ S} (he : e ≫ s = t) :
    Scheme.pointSmallEtale t ⟶ Scheme.pointSmallEtale s :=
  ⟨Functor.whiskerLeft (Scheme.Etale.forget S)
    (coyoneda.map (Over.homMk e he : Over.mk t ⟶ Over.mk s).op)⟩

lemma pointHomOfFac_app (s : Spec (.of Ω) ⟶ S) (e : Spec (.of Ω') ⟶ Spec (.of Ω))
    {t : Spec (.of Ω') ⟶ S} (he : e ≫ s = t) (V : S.Etale)
    (l : (Scheme.pointSmallEtale s).fiber.obj V) :
    ((pointHomOfFac s e he).hom.app V l).left = e ≫ l.left := rfl

end Fac

end WeilConjectures.HigherDirectImage.Sp


