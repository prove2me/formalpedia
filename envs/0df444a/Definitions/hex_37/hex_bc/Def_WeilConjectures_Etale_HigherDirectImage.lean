-- Prove2me | Definitions.hex_37.hex_bc.Def_WeilConjectures_Etale_HigherDirectImage
-- name    : WeilConjectures_Etale_HigherDirectImage
-- status  : Definition
-- author  : @Idealson
-- created : 2026-11-26T08:54:50.733299+00:00
-- url     : https://prove2.me/theorems/37bc7351-7dfa-4550-8674-ce51e06663e0
-- title:
--   Higher direct images of abelian étale sheaves
-- statement:
--   Let $(C,J)$ be a site as for the free abelian sheaf, with $\operatorname{Ext}$ groups.
--
--   - The free abelian sheaf is a functor $U\mapsto\mathbb Z[U]$, and $\operatorname{Hom}(\mathbb Z[U],F)\simeq F(U)$ is natural in $U$ and additive; hence $\operatorname{Ext}^0(\mathbb Z[U],F)\cong F(U)$ as groups, naturally in $U$.
--   - For a functor $\Phi\colon C'\to C$ and $q\ge0$, the **relative cohomology presheaf** of an abelian sheaf $G$ is $U\mapsto\operatorname{Ext}^q(\mathbb Z[\Phi U],G)$ on $C'$, functorial in $G$. In degree $0$ it is $U\mapsto G(\Phi U)$.
--   - For a morphism of schemes $f\colon Y\to X$, the **higher direct image** $R^qf_*G$ is the sheafification, on the small étale site of $X$, of $U\mapsto\operatorname{Ext}^q(\mathbb Z[Y\times_XU],G)=H^q(Y\times_XU,G)$. It is a functor of $G$, with a canonical map from the presheaf to its sheafification.
--   - $R^0f_*\cong f_*$, naturally.
--
--   Here $R^qf_*$ is defined by this formula; it is not defined as a derived functor, and no comparison with the derived functor of $f_*$ is part of this bundle.
-- source:
--   Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Definition 35.4 (tag 04I2), p. 47, and Lemma 51.6 (tag 03Q8), p. 76, which identifies the derived functor with the sheafification used here as the definition. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Mathlib.Algebra.Category.Grp.AB
import Mathlib.Algebra.Homology.DerivedCategory.Ext.Basic
import Mathlib.AlgebraicGeometry.Sites.Proetale
import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Sheaf
import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.HasExt
import Mathlib.CategoryTheory.Abelian.ShortExact
import Mathlib.CategoryTheory.Adjunction.CompositionIso
import Mathlib.CategoryTheory.Adjunction.Unique
import Mathlib.CategoryTheory.Functor.OfSequence
import Mathlib.CategoryTheory.Limits.ExactFunctor
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Terminal
import Mathlib.CategoryTheory.Sites.ConstantSheaf
import Mathlib.CategoryTheory.Sites.Pullback
import Mathlib.CategoryTheory.Sites.SheafCohomology.Basic
import Mathlib.NumberTheory.Padics.RingHoms
import Definitions.hex_28.hex_e5.Def_FiniteFields_Etale_Cohomology
import Definitions.hex_33.hex_fa.Def_FiniteFields_Etale_ConstantPullback
import Definitions.hex_d5.hex_e0.Def_FiniteFields_Etale_ConstantPullbackCoherence
import Definitions.hex_e8.hex_64.Def_FiniteFields_Etale_ExactPullback
import Definitions.hex_b6.hex_40.Def_FiniteFields_Etale_FiniteCoefficients
import Definitions.hex_9d.hex_23.Def_FiniteFields_Etale_FiniteCoefficientsSurjectivity
import Definitions.hex_6f.hex_e5.Def_FiniteFields_Etale_Functoriality
import Definitions.hex_cf.hex_4b.Def_FiniteFields_Etale_FunctorialityIdentity
import Definitions.hex_1b.hex_7c.Def_FiniteFields_Etale_Sites
import Definitions.hex_9c.hex_bd.Def_WeilConjectures_Etale_AffineEtaleCharts
import Definitions.hex_a0.hex_9d.Def_WeilConjectures_Etale_ExtAdjunction
import Definitions.hex_74.hex_0d.Def_WeilConjectures_Etale_FreeSheaf
import Definitions.hex_6f.hex_bc.Def_WeilConjectures_Etale_Gm
import Definitions.hex_42.hex_6a.Def_WeilConjectures_Etale_Pullback
import Definitions.hex_f9.hex_ae.Def_WeilConjectures_Etale_RelativeAcyclicity
import Definitions.hex_ea.hex_42.Def_WeilConjectures_Etale_SepClosed
import Definitions.hex_8d.hex_ef.Def_WeilConjectures_Etale_SmallEtaleInstances

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Higher direct images of abelian étale sheaves -/

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite Abelian AlgebraicGeometry FiniteFields.Etale

namespace WeilConjectures.Etale

set_option backward.isDefEq.respectTransparency.types false

universe u

section Generic

variable {C : Type (u + 1)} [Category.{u} C] (J : GrothendieckTopology C)
  [HasSheafify J Ab.{u + 1}]

/-- The free abelian sheaf on an object, as a functor of the object. -/
abbrev freeSheafFunctor : C ⥤ Sheaf J Ab.{u + 1} where
  obj U := freeSheaf J U
  map g := (presheafToSheaf J Ab.{u + 1}).map
    (Functor.whiskerRight (uliftYoneda.{u + 1}.map g) AddCommGrpCat.free)
  map_id U := by
    rw [uliftYoneda.map_id, Functor.whiskerRight_id']
    exact (presheafToSheaf J Ab.{u + 1}).map_id (freePresheaf U)
  map_comp f g := by
    rw [uliftYoneda.map_comp, Functor.whiskerRight_comp]
    exact (presheafToSheaf J Ab.{u + 1}).map_comp _ _

lemma homFreeSheafEquiv_naturality {U U' : C} (g : U ⟶ U') {F : Sheaf J Ab.{u + 1}}
    (α : freeSheaf J U' ⟶ F) :
    homFreeSheafEquiv J U F ((freeSheafFunctor J).map g ≫ α) =
      F.obj.map g.op (homFreeSheafEquiv J U' F α) := by
  simp only [homFreeSheafEquiv, Equiv.trans_apply, homFreeEquiv₁, homFreeEquiv₂]
  erw [Adjunction.homEquiv_naturality_left, Adjunction.homEquiv_naturality_left]
  exact (uliftYonedaEquiv_naturality (F := F.obj ⋙ forget Ab) _ g.op).symm

lemma homFreeSheafEquiv_eq {U : C} {F : Sheaf J Ab.{u + 1}} (α : freeSheaf J U ⟶ F) :
    homFreeSheafEquiv J U F α = α.hom.app (op U) (homFreeSheafEquiv J U _ (𝟙 _)) := by
  rw [← homFreeSheafEquiv_comp, Category.id_comp]

lemma homFreeSheafEquiv_add {U : C} {F : Sheaf J Ab.{u + 1}} (α β : freeSheaf J U ⟶ F) :
    homFreeSheafEquiv J U F (α + β) = homFreeSheafEquiv J U F α + homFreeSheafEquiv J U F β := by
  rw [homFreeSheafEquiv_eq, homFreeSheafEquiv_eq J α, homFreeSheafEquiv_eq J β]
  rfl

variable [HasExt.{u + 1} (Sheaf J Ab.{u + 1})]

/-- The additive isomorphism between `Ext` of degree 0 from the free abelian sheaf on `U` to `F` and the sections of `F` over `U`. -/
def extFreeZeroAddEquiv (U : C) (F : Sheaf J Ab.{u + 1}) :
    Ext (freeSheaf J U) F 0 ≃+ ToType (F.obj.obj (op U)) where
  toEquiv := extFreeZeroEquiv J U F
  map_add' x y := by
    obtain ⟨a, rfl⟩ := (Ext.mk₀_bijective _ _).2 x
    obtain ⟨b, rfl⟩ := (Ext.mk₀_bijective _ _).2 y
    have h₀ : ∀ (f : freeSheaf J U ⟶ F), Ext.homEquiv₀ (Ext.mk₀ f) = f :=
      fun f ↦ Ext.homEquiv₀.apply_symm_apply f
    simp only [extFreeZeroEquiv, Equiv.toFun_as_coe, Equiv.trans_apply, ← Ext.mk₀_add, h₀]
    exact homFreeSheafEquiv_add J a b

lemma extFreeZeroEquiv_naturality {U U' : C} (g : U ⟶ U') {F : Sheaf J Ab.{u + 1}}
    (x : Ext (freeSheaf J U') F 0) :
    extFreeZeroEquiv J U F ((Ext.mk₀ ((freeSheafFunctor J).map g)).comp x (zero_add 0)) =
      F.obj.map g.op (extFreeZeroEquiv J U' F x) := by
  obtain ⟨a, rfl⟩ := (Ext.mk₀_bijective _ _).2 x
  have h₀ : ∀ {A B : Sheaf J Ab.{u + 1}} (f : A ⟶ B), Ext.homEquiv₀ (Ext.mk₀ f) = f :=
    fun f ↦ Ext.homEquiv₀.apply_symm_apply f
  simp only [extFreeZeroEquiv, Equiv.trans_apply, h₀]
  erw [Ext.mk₀_comp_mk₀, h₀]
  exact homFreeSheafEquiv_naturality J g a

variable {C' : Type (u + 1)} [Category.{u} C'] (Φ : C' ⥤ C)

/-- The relative cohomology presheaf: for a functor `Φ` and a sheaf `G`, the presheaf `U ↦ Ext^q(ℤ[Φ U], G)`, functorial in `G`. -/
def relH (q : ℕ) : Sheaf J Ab.{u + 1} ⥤ C'ᵒᵖ ⥤ Ab.{u + 1} where
  obj G :=
    { obj U := AddCommGrpCat.of (Ext (freeSheaf J (Φ.obj U.unop)) G q)
      map {U U'} g := AddCommGrpCat.ofHom (AddMonoidHom.mk'
        (fun x ↦ (Ext.mk₀ ((freeSheafFunctor J).map (Φ.map g.unop))).comp x (zero_add q))
        (fun a b ↦ by simp [Ext.comp_add]))
      map_id U := by
        ext x
        change (Ext.mk₀ ((freeSheafFunctor J).map (Φ.map (𝟙 U).unop))).comp x (zero_add q) = x
        rw [unop_id, Φ.map_id, (freeSheafFunctor J).map_id, Ext.mk₀_id_comp]
      map_comp {U U' U''} g g' := by
        ext x
        change (Ext.mk₀ ((freeSheafFunctor J).map (Φ.map (g ≫ g').unop))).comp x (zero_add q) =
          (Ext.mk₀ ((freeSheafFunctor J).map (Φ.map g'.unop))).comp
            ((Ext.mk₀ ((freeSheafFunctor J).map (Φ.map g.unop))).comp x (zero_add q)) (zero_add q)
        rw [unop_comp, Φ.map_comp, (freeSheafFunctor J).map_comp, ← Ext.mk₀_comp_mk₀,
          Ext.comp_assoc_of_second_deg_zero] }
  map {G G'} φ :=
    { app U := AddCommGrpCat.ofHom (AddMonoidHom.mk' (fun x ↦ x.comp (Ext.mk₀ φ) (add_zero q))
        (fun a b ↦ by simp [Ext.add_comp]))
      naturality {U U'} g := by
        ext x
        simp }
  map_id G := by
    ext U x
    simp
  map_comp {G G' G''} φ ψ := by
    ext U x
    simp [Ext.mk₀_comp_mk₀]

@[simp]
lemma relH_obj_obj (q : ℕ) (G : Sheaf J Ab.{u + 1}) (U : C'ᵒᵖ) :
    ((relH J Φ q).obj G).obj U = AddCommGrpCat.of (Ext (freeSheaf J (Φ.obj U.unop)) G q) := rfl

lemma relH_map_app_apply (q : ℕ) {G G' : Sheaf J Ab.{u + 1}} (φ : G ⟶ G') (U : C'ᵒᵖ)
    (x : Ext (freeSheaf J (Φ.obj U.unop)) G q) :
    ((relH J Φ q).map φ).app U x = x.comp (Ext.mk₀ φ) (add_zero q) := rfl

/-- In degree 0, the relative cohomology presheaf of `G` is the presheaf `U ↦ G(Φ U)`. -/
def relHZeroIso :
    relH J Φ 0 ≅ sheafToPresheaf J Ab.{u + 1} ⋙ (Functor.whiskeringLeft _ _ _).obj Φ.op :=
  NatIso.ofComponents (fun G ↦ NatIso.ofComponents
    (fun U ↦ (extFreeZeroAddEquiv J (Φ.obj U.unop) G).toAddCommGrpIso)
    (fun {U U'} g ↦ by
      ext x
      exact extFreeZeroEquiv_naturality J (Φ.map g.unop) x))
    (fun {G G'} φ ↦ by
      ext U x
      exact extFreeZeroEquiv_comp J x φ)

end Generic

variable {X Y : Scheme.{u}} (f : Y ⟶ X)

/-- The higher direct image `R^q f_*` of abelian étale sheaves: the sheafification of the presheaf of cohomology groups of the base changes. -/
def higherDirectImage (q : ℕ) : SmallEtaleAbelianSheaf Y ⥤ SmallEtaleAbelianSheaf X :=
  relH (smallEtaleSiteTopology Y) (smallEtaleBaseChange f) q ⋙
    presheafToSheaf (smallEtaleSiteTopology X) Ab.{u + 1}

/-- The presheaf `U ↦ Ext^q(ℤ[Y ×_X U], G)` on the small étale site of `X`. -/
abbrev relHPre (q : ℕ) (G : SmallEtaleAbelianSheaf Y) : (SmallEtaleSite X)ᵒᵖ ⥤ Ab.{u + 1} :=
  (relH (smallEtaleSiteTopology Y) (smallEtaleBaseChange f) q).obj G

/-- The canonical map from the presheaf of cohomology of base changes to the higher direct image, its sheafification. -/
def toHigherDirectImage (q : ℕ) (G : SmallEtaleAbelianSheaf Y) :
    relHPre f q G ⟶ ((higherDirectImage f q).obj G).obj :=
  toSheafify (smallEtaleSiteTopology X) (relHPre f q G)

/-- The higher direct image of degree 0 is the direct image. -/
def higherDirectImageZeroIso : higherDirectImage f 0 ≅ smallEtalePushforward f :=
  Functor.isoWhiskerRight (relHZeroIso (smallEtaleSiteTopology Y) (smallEtaleBaseChange f))
      (presheafToSheaf (smallEtaleSiteTopology X) Ab.{u + 1}) ≪≫
    Functor.isoWhiskerRight ((smallEtaleBaseChange f).sheafPushforwardContinuousCompSheafToPresheafIso
      Ab.{u + 1} (smallEtaleSiteTopology X) (smallEtaleSiteTopology Y)).symm _ ≪≫
    Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft _ (asIso (sheafificationAdjunction (smallEtaleSiteTopology X)
      Ab.{u + 1}).counit) ≪≫ Functor.rightUnitor _

/-- The presheaf of cohomology of base changes, as a functor of the sheaf. -/
abbrev relHFunctor (q : ℕ) : SmallEtaleAbelianSheaf Y ⥤ (SmallEtaleSite X)ᵒᵖ ⥤ Ab.{u + 1} :=
  relH (smallEtaleSiteTopology Y) (smallEtaleBaseChange f) q

end WeilConjectures.Etale


