-- Prove2me | Definitions.hex_05.hex_93.Def_WeilConjectures_Etale_HigherDirectImageDerived
-- name    : WeilConjectures_Etale_HigherDirectImageDerived
-- status  : Definition
-- author  : @Idealson
-- created : 2026-11-26T09:06:18.942977+00:00
-- url     : https://prove2.me/theorems/0593d647-e674-5d85-bcb0-9bccbe20bcb3
-- title:
--   Higher direct images as right derived functors
-- statement:
--   Let $\Phi\colon C'\to C$ be a continuous functor of sites, $G$ an abelian sheaf on $C$ and $R$ an injective resolution of $G$.
--
--   - For $n\ge0$ there is a morphism of presheaves from $U\mapsto\operatorname{Ext}^{n+1}(\mathbb Z[\Phi U],G)$ to the $(n+1)$-st cohomology sheaf of $\Phi_*R$, sending the class of a cocycle to its class. It is locally surjective and locally injective.
--   - Hence the sheafification of $U\mapsto\operatorname{Ext}^{n+1}(\mathbb Z[\Phi U],G)$ is isomorphic to $H^{n+1}(\Phi_*R)$.
--   - For a morphism of schemes $f\colon Y\to X$ and an abelian étale sheaf $G$ on $Y$: $R^{n+1}f_*G\cong H^{n+1}(f_*R)$, and for every $q$, the higher direct image defined by sheafification is isomorphic to the value at $G$ of the $q$-th right derived functor of $f_*$.
--
--   The last isomorphism is given objectwise; naturality in $G$ is not stated.
-- source:
--   Stacks Project, chapter Cohomology on Sites (chapter PDF compiled 2026-07-14), Lemma 7.4 (tag 072W), p. 8; Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Lemma 51.6 (tag 03Q8), p. 76. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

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
import Definitions.hex_37.hex_bc.Def_WeilConjectures_Etale_HigherDirectImage
import Definitions.hex_42.hex_6a.Def_WeilConjectures_Etale_Pullback
import Definitions.hex_f9.hex_ae.Def_WeilConjectures_Etale_RelativeAcyclicity
import Definitions.hex_ea.hex_42.Def_WeilConjectures_Etale_SepClosed
import Definitions.hex_8d.hex_ef.Def_WeilConjectures_Etale_SmallEtaleInstances

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Higher direct images as right derived functors -/

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite Abelian AlgebraicGeometry FiniteFields.Etale

namespace WeilConjectures.Etale

set_option backward.isDefEq.respectTransparency.types false

universe u

section Generic

variable {C : Type (u + 1)} [Category.{u} C] {J : GrothendieckTopology C}
  [HasSheafify J Ab.{u + 1}]

lemma homFreeSheafEquiv_zero {U : C} {F : Sheaf J Ab.{u + 1}} :
    homFreeSheafEquiv J U F 0 = 0 := by
  rw [homFreeSheafEquiv_eq]
  rfl

lemma imageSieve_mem_of_exact {S : ShortComplex (Sheaf J Ab.{u + 1})} (hS : S.Exact) {U : C}
    (z : ToType (S.X₂.obj.obj (op U))) (hz : S.g.hom.app (op U) z = 0) :
    Presheaf.imageSieve S.f.hom z ∈ J U := by
  set zh := (homFreeSheafEquiv J U S.X₂).symm z
  have hzh : zh ≫ S.g = 0 := (homFreeSheafEquiv J U S.X₃).injective (by
    rw [homFreeSheafEquiv_comp, Equiv.apply_symm_apply, hz, homFreeSheafEquiv_zero])
  set w := homFreeSheafEquiv J U _ (kernel.lift S.g zh hzh)
  have hw : (kernel.ι S.g).hom.app (op U) w = z := by
    rw [← homFreeSheafEquiv_comp, kernel.lift_ι, Equiv.apply_symm_apply]
  have : Epi (kernel.lift S.g S.f S.zero) := hS.epi_kernelLift
  have hls := (Sheaf.isLocallySurjective_iff_epi' Ab.{u + 1} (kernel.lift S.g S.f S.zero)).2 this
  refine J.superset_covering ?_ (Presheaf.imageSieve_mem J (kernel.lift S.g S.f S.zero).hom w)
  rintro V g ⟨y, hy⟩
  refine ⟨y, ?_⟩
  have h1 : S.f.hom.app (op V) y = (kernel.ι S.g).hom.app (op V)
      ((kernel.lift S.g S.f S.zero).hom.app (op V) y) := by
    rw [← ConcreteCategory.comp_apply, ← NatTrans.comp_app, ← ObjectProperty.FullSubcategory.comp_hom, kernel.lift_ι]
  rw [h1, hy, ← ConcreteCategory.comp_apply, (kernel.ι S.g).hom.naturality,
    ConcreteCategory.comp_apply, hw]

omit [HasSheafify J Ab.{u + 1}] in

lemma isLocallyInjective_of_zero {P Q : Cᵒᵖ ⥤ Ab.{u + 1}} (φ : P ⟶ Q)
    (h : ∀ (U : Cᵒᵖ) (x : ToType (P.obj U)), φ.app U x = 0 →
      Presheaf.equalizerSieve x 0 ∈ J U.unop) :
    Presheaf.IsLocallyInjective J φ where
  equalizerSieve_mem {U} x y hxy := by
    refine J.superset_covering ?_ (h U (x - y) (by rw [map_sub, hxy, sub_self]))
    intro V g hg
    change P.map g.op x = P.map g.op y
    have hg' : P.map g.op (x - y) = P.map g.op 0 := hg
    rwa [map_sub, map_zero, sub_eq_zero] at hg'

lemma isIso_sheafifyHom {P : Cᵒᵖ ⥤ Ab.{u + 1}} {F : Sheaf J Ab.{u + 1}} (φ : P ⟶ F.obj)
    [Presheaf.IsLocallyInjective J φ] [Presheaf.IsLocallySurjective J φ] :
    IsIso (((sheafificationAdjunction J Ab.{u + 1}).homEquiv P F).symm φ) := by
  set ψ := ((sheafificationAdjunction J Ab.{u + 1}).homEquiv P F).symm φ
  have fac : toSheafify J P ≫ ψ.hom = φ := by
    have := ((sheafificationAdjunction J Ab.{u + 1}).homEquiv P F).apply_symm_apply φ
    rwa [Adjunction.homEquiv_unit, sheafificationAdjunction_unit_app] at this
  have : Presheaf.IsLocallyInjective J ψ.hom :=
    Presheaf.isLocallyInjective_of_isLocallyInjective_of_isLocallySurjective_fac J φ fac
  have : Presheaf.IsLocallySurjective J ψ.hom :=
    Presheaf.isLocallySurjective_of_isLocallySurjective_fac J fac
  exact (Sheaf.isLocallyBijective_iff_isIso ψ).1 ⟨‹_›, ‹_›⟩

variable {C' : Type (u + 1)} [Category.{u} C'] (J' : GrothendieckTopology C')
  [HasSheafify J' Ab.{u + 1}] (Φ : C' ⥤ C) [Φ.IsContinuous J' J]

/-- Morphisms from the free sheaf on `Φ U` to `A` correspond to morphisms from the free sheaf on `U` to the direct image of `A`. -/
def trFree (U : C') (A : Sheaf J Ab.{u + 1}) :
    (freeSheaf J (Φ.obj U) ⟶ A) ≃ (freeSheaf J' U ⟶ (Φ.sheafPushforwardContinuous Ab.{u + 1} J' J).obj A) :=
  (homFreeSheafEquiv J (Φ.obj U) A).trans (homFreeSheafEquiv J' U ((Φ.sheafPushforwardContinuous Ab.{u + 1} J' J).obj A)).symm

lemma homFreeSheafEquiv_trFree {U : C'} {A : Sheaf J Ab.{u + 1}} (c : freeSheaf J (Φ.obj U) ⟶ A) :
    homFreeSheafEquiv J' U ((Φ.sheafPushforwardContinuous Ab.{u + 1} J' J).obj A) (trFree J' Φ U A c) = homFreeSheafEquiv J (Φ.obj U) A c :=
  Equiv.apply_symm_apply _ _

lemma trFree_comp {U : C'} {A B : Sheaf J Ab.{u + 1}} (c : freeSheaf J (Φ.obj U) ⟶ A)
    (φ : A ⟶ B) : trFree J' Φ U B (c ≫ φ) = trFree J' Φ U A c ≫ (Φ.sheafPushforwardContinuous Ab.{u + 1} J' J).map φ := by
  apply (homFreeSheafEquiv J' U ((Φ.sheafPushforwardContinuous Ab.{u + 1} J' J).obj B)).injective
  rw [homFreeSheafEquiv_trFree, homFreeSheafEquiv_comp, homFreeSheafEquiv_comp,
    homFreeSheafEquiv_trFree]
  rfl

lemma trFree_naturality {U U' : C'} (g : U' ⟶ U) {A : Sheaf J Ab.{u + 1}}
    (c : freeSheaf J (Φ.obj U) ⟶ A) :
    trFree J' Φ U' A ((freeSheafFunctor J).map (Φ.map g) ≫ c) =
      (freeSheafFunctor J').map g ≫ trFree J' Φ U A c := by
  apply (homFreeSheafEquiv J' U' ((Φ.sheafPushforwardContinuous Ab.{u + 1} J' J).obj A)).injective
  refine ((homFreeSheafEquiv_trFree J' Φ _).trans ?_).trans
    (homFreeSheafEquiv_naturality J' g (trFree J' Φ U A c)).symm
  refine (homFreeSheafEquiv_naturality J (Φ.map g) c).trans ?_
  exact congrArg (A.obj.map (Φ.map g).op) (homFreeSheafEquiv_trFree J' Φ c).symm

lemma trFree_add {U : C'} {A : Sheaf J Ab.{u + 1}} (c c' : freeSheaf J (Φ.obj U) ⟶ A) :
    trFree J' Φ U A (c + c') = trFree J' Φ U A c + trFree J' Φ U A c' := by
  apply (homFreeSheafEquiv J' U ((Φ.sheafPushforwardContinuous Ab.{u + 1} J' J).obj A)).injective
  rw [homFreeSheafEquiv_add, homFreeSheafEquiv_trFree, homFreeSheafEquiv_trFree,
    homFreeSheafEquiv_trFree, homFreeSheafEquiv_add]
  rfl

lemma trFree_zero {U : C'} {A : Sheaf J Ab.{u + 1}} : trFree J' Φ U A 0 = 0 := by
  simpa using trFree_add J' Φ (0 : freeSheaf J (Φ.obj U) ⟶ A) 0

variable {G : Sheaf J Ab.{u + 1}}
  (R : InjectiveResolution G) (n : ℕ)

/-- The direct image of the cocomplex of an injective resolution. -/
abbrev pushCx : CochainComplex (Sheaf J' Ab.{u + 1}) ℕ :=
  ((Φ.sheafPushforwardContinuous Ab.{u + 1} J' J).mapHomologicalComplex _).obj R.cocomplex

lemma trFree_comp_d {U : C'} {c : freeSheaf J (Φ.obj U) ⟶ R.cocomplex.X (n + 1)}
    (hc : c ≫ R.cocomplex.d (n + 1) (n + 2) = 0) :
    trFree J' Φ U _ c ≫ (pushCx J' Φ R).d (n + 1) (n + 2) = 0 := by
  change trFree J' Φ U _ c ≫ (Φ.sheafPushforwardContinuous Ab.{u + 1} J' J).map (R.cocomplex.d (n + 1) (n + 2)) = 0
  rw [← trFree_comp, hc, trFree_zero]

/-- The class, in the cohomology sheaf of the direct image complex, of a cocycle of the injective resolution over `Φ U`. -/
def cocycleClass {U : C'} (c : freeSheaf J (Φ.obj U) ⟶ R.cocomplex.X (n + 1))
    (hc : c ≫ R.cocomplex.d (n + 1) (n + 2) = 0) :
    ToType (((pushCx J' Φ R).homology (n + 1)).obj.obj (op U)) :=
  homFreeSheafEquiv J' U _ ((pushCx J' Φ R).liftCycles (trFree J' Φ U _ c) (n + 2) (by simp)
    (trFree_comp_d J' Φ R n hc) ≫ (pushCx J' Φ R).homologyπ (n + 1))

lemma cocycleClass_add {U : C'} (c c' : freeSheaf J (Φ.obj U) ⟶ R.cocomplex.X (n + 1))
    (hc : c ≫ R.cocomplex.d (n + 1) (n + 2) = 0) (hc' : c' ≫ R.cocomplex.d (n + 1) (n + 2) = 0) :
    cocycleClass J' Φ R n (c + c') (by simp [hc, hc']) =
      cocycleClass J' Φ R n c hc + cocycleClass J' Φ R n c' hc' := by
  have h : (pushCx J' Φ R).liftCycles (trFree J' Φ U _ (c + c')) (n + 2) (by simp)
      (trFree_comp_d J' Φ R n (by simp [hc, hc'])) =
      (pushCx J' Φ R).liftCycles (trFree J' Φ U _ c) (n + 2) (by simp)
        (trFree_comp_d J' Φ R n hc) +
      (pushCx J' Φ R).liftCycles (trFree J' Φ U _ c') (n + 2) (by simp)
        (trFree_comp_d J' Φ R n hc') := by
    rw [← cancel_mono ((pushCx J' Φ R).iCycles (n + 1))]
    simp only [Preadditive.add_comp, HomologicalComplex.liftCycles_i, trFree_add]
    rfl
  simp only [cocycleClass]
  rw [h, Preadditive.add_comp, homFreeSheafEquiv_add]

lemma cocycleClass_zero {U : C'} :
    cocycleClass J' Φ R n (U := U) 0 (by simp) = 0 := by
  have h := cocycleClass_add J' Φ R n (U := U) 0 0 (by simp) (by simp)
  simp only [add_zero] at h
  exact add_left_cancel (h.symm.trans (add_zero _).symm)

variable [HasExt.{u + 1} (Sheaf J Ab.{u + 1})]

lemma cocycleClass_eq {U : C'} (c c' : freeSheaf J (Φ.obj U) ⟶ R.cocomplex.X (n + 1))
    (hc : c ≫ R.cocomplex.d (n + 1) (n + 2) = 0) (hc' : c' ≫ R.cocomplex.d (n + 1) (n + 2) = 0)
    (h : R.extMk c (n + 2) rfl hc = R.extMk c' (n + 2) rfl hc') :
    cocycleClass J' Φ R n c hc = cocycleClass J' Φ R n c' hc' := by
  have h0 : R.extMk (c - c') (n + 2) rfl (by simp [hc, hc']) = 0 := by
    rw [← InjectiveResolution.sub_extMk _ _ _ _ _ hc hc', h, sub_self]
  obtain ⟨b, hb⟩ := (R.extMk_eq_zero_iff (c - c') (n + 2) rfl _ n rfl).1 h0
  have key : cocycleClass J' Φ R n (c - c') (by simp [hc, hc']) = 0 := by
    rw [cocycleClass, (pushCx J' Φ R).liftCycles_homologyπ_eq_zero_of_boundary _ _ _
      (trFree J' Φ U _ b) (by
        change _ = trFree J' Φ U _ b ≫ (Φ.sheafPushforwardContinuous Ab.{u + 1} J' J).map (R.cocomplex.d n (n + 1))
        rw [← trFree_comp, hb]), homFreeSheafEquiv_zero]
  have hadd := cocycleClass_add J' Φ R n (c - c') c' (by simp [hc, hc']) hc'
  simp only [sub_add_cancel, key, zero_add] at hadd
  exact hadd

/-- The map from `Ext^{n+1}(ℤ[Φ U], G)` to the sections over `U` of the cohomology sheaf of the direct image of an injective resolution. -/
def extToHomology (U : C') (x : Ext (freeSheaf J (Φ.obj U)) G (n + 1)) :
    ToType (((pushCx J' Φ R).homology (n + 1)).obj.obj (op U)) :=
  cocycleClass J' Φ R n (R.extMk_surjective x (n + 2) rfl).choose
    (R.extMk_surjective x (n + 2) rfl).choose_spec.choose

lemma extToHomology_extMk {U : C'} (c : freeSheaf J (Φ.obj U) ⟶ R.cocomplex.X (n + 1))
    (hc : c ≫ R.cocomplex.d (n + 1) (n + 2) = 0) :
    extToHomology J' Φ R n U (R.extMk c (n + 2) rfl hc) = cocycleClass J' Φ R n c hc :=
  cocycleClass_eq J' Φ R n _ _ _ _
    (R.extMk_surjective (R.extMk c (n + 2) rfl hc) (n + 2) rfl).choose_spec.choose_spec

/-- The map `extToHomology`, as an additive map. -/
def extToHomologyHom (U : C') :
    Ext (freeSheaf J (Φ.obj U)) G (n + 1) →+
      ToType (((pushCx J' Φ R).homology (n + 1)).obj.obj (op U)) where
  toFun := extToHomology J' Φ R n U
  map_zero' := by
    have h := extToHomology_extMk J' Φ R n (U := U) 0 (by simp)
    rw [InjectiveResolution.extMk_zero] at h
    exact h.trans (cocycleClass_zero J' Φ R n)
  map_add' x y := by
    obtain ⟨c, hc, rfl⟩ := R.extMk_surjective x (n + 2) rfl
    obtain ⟨c', hc', rfl⟩ := R.extMk_surjective y (n + 2) rfl
    rw [InjectiveResolution.add_extMk, extToHomology_extMk, extToHomology_extMk,
      extToHomology_extMk, cocycleClass_add]

lemma extToHomology_naturality {U U' : C'} (g : U' ⟶ U)
    (x : Ext (freeSheaf J (Φ.obj U)) G (n + 1)) :
    extToHomology J' Φ R n U'
        ((Ext.mk₀ ((freeSheafFunctor J).map (Φ.map g))).comp x (zero_add _)) =
      ((pushCx J' Φ R).homology (n + 1)).obj.map g.op (extToHomology J' Φ R n U x) := by
  obtain ⟨c, hc, rfl⟩ := R.extMk_surjective x (n + 2) rfl
  rw [InjectiveResolution.mk₀_comp_extMk, extToHomology_extMk, extToHomology_extMk,
    cocycleClass, cocycleClass, ← homFreeSheafEquiv_naturality J' g,
    HomologicalComplex.comp_liftCycles_assoc]
  have e : ∀ (k₁ k₂ : freeSheaf J' U' ⟶ (pushCx J' Φ R).X (n + 1)) (h₁ h₂), k₁ = k₂ →
      (pushCx J' Φ R).liftCycles k₁ (n + 2) (by simp) h₁ =
        (pushCx J' Φ R).liftCycles k₂ (n + 2) (by simp) h₂ := by
    rintro _ _ _ _ rfl
    rfl
  exact congrArg (fun t ↦ homFreeSheafEquiv J' U' _ (t ≫ (pushCx J' Φ R).homologyπ (n + 1)))
    (e _ _ _ _ (trFree_naturality J' Φ g c))

/-- The morphism from the presheaf `U ↦ Ext^{n+1}(ℤ[Φ U], G)` to the cohomology sheaf of the direct image of an injective resolution. -/
def relHToHomology : (relH J Φ (n + 1)).obj G ⟶ ((pushCx J' Φ R).homology (n + 1)).obj where
  app U := AddCommGrpCat.ofHom (extToHomologyHom J' Φ R n U.unop)
  naturality {U U'} g := by
    ext x
    exact extToHomology_naturality J' Φ R n g.unop x

lemma relHToHomology_app_apply (U : C'ᵒᵖ) (x : Ext (freeSheaf J (Φ.obj U.unop)) G (n + 1)) :
    (relHToHomology J' Φ R n).app U x = extToHomology J' Φ R n U.unop x := rfl

instance relHToHomology_isLocallySurjective : Presheaf.IsLocallySurjective J' (relHToHomology J' Φ R n) where
  imageSieve_mem {U} s := by
    have : Sheaf.IsLocallySurjective ((pushCx J' Φ R).homologyπ (n + 1)) :=
      (Sheaf.isLocallySurjective_iff_epi' Ab.{u + 1} _).2 inferInstance
    refine J'.superset_covering ?_
      (Presheaf.imageSieve_mem J' ((pushCx J' Φ R).homologyπ (n + 1)).hom s)
    rintro V g ⟨z, hz⟩
    obtain ⟨zh, rfl⟩ := (homFreeSheafEquiv J' V _).surjective z
    let c := (trFree J' Φ V _).symm (zh ≫ (pushCx J' Φ R).iCycles (n + 1))
    have hc : c ≫ R.cocomplex.d (n + 1) (n + 2) = 0 := by
      apply (trFree J' Φ V _).injective
      rw [trFree_comp, trFree_zero, Equiv.apply_symm_apply]
      change (zh ≫ (pushCx J' Φ R).iCycles (n + 1)) ≫ (pushCx J' Φ R).d (n + 1) (n + 2) = 0
      rw [Category.assoc, HomologicalComplex.iCycles_d, comp_zero]
    have hlift : (pushCx J' Φ R).liftCycles (trFree J' Φ V _ c) (n + 2) (by simp)
        (trFree_comp_d J' Φ R n hc) = zh := by
      rw [← cancel_mono ((pushCx J' Φ R).iCycles (n + 1)), HomologicalComplex.liftCycles_i,
        Equiv.apply_symm_apply]
      rfl
    refine ⟨(R.extMk c (n + 2) rfl hc : Ext (freeSheaf J (Φ.obj V)) G (n + 1)), ?_⟩
    refine ((relHToHomology_app_apply J' Φ R n (op V) _).trans
      (extToHomology_extMk J' Φ R n c hc)).trans ?_
    rw [cocycleClass, hlift, homFreeSheafEquiv_comp]
    exact hz

instance relHToHomology_isLocallyInjective : Presheaf.IsLocallyInjective J' (relHToHomology J' Φ R n) := by
  refine isLocallyInjective_of_zero _ fun U x hx ↦ ?_
  obtain ⟨c, hc, rfl⟩ := R.extMk_surjective (X := freeSheaf J (Φ.obj U.unop)) x (n + 2) rfl
  have hx' := (relHToHomology_app_apply J' Φ R n U _).symm.trans hx
  rw [extToHomology_extMk, cocycleClass, homFreeSheafEquiv_comp] at hx'
  have hS : (ShortComplex.mk ((pushCx J' Φ R).toCycles n (n + 1))
      ((pushCx J' Φ R).homologyπ (n + 1))
      ((pushCx J' Φ R).toCycles_comp_homologyπ n (n + 1))).Exact :=
    ShortComplex.exact_of_g_is_cokernel _ ((pushCx J' Φ R).homologyIsCokernel n (n + 1) (by simp))
  refine J'.superset_covering ?_ (imageSieve_mem_of_exact hS _ hx')
  rintro V g ⟨y, hy⟩
  obtain ⟨yh, rfl⟩ := (homFreeSheafEquiv J' V
    ((Φ.sheafPushforwardContinuous Ab.{u + 1} J' J).obj (R.cocomplex.X n))).surjective y
  dsimp only at hy
  change ((relH J Φ (n + 1)).obj G).map g.op _ = ((relH J Φ (n + 1)).obj G).map g.op 0
  rw [map_zero]
  refine (InjectiveResolution.mk₀_comp_extMk R c (n + 2) rfl hc _).trans
    ((R.extMk_eq_zero_iff _ _ _ _ n rfl).2 ⟨(trFree J' Φ V _).symm yh, ?_⟩)
  apply (trFree J' Φ V _).injective
  refine ((trFree_comp J' Φ _ _).trans ?_).trans (trFree_naturality J' Φ g c).symm
  rw [Equiv.apply_symm_apply]
  apply (homFreeSheafEquiv J' V _).injective
  have e1 : yh ≫ (Φ.sheafPushforwardContinuous Ab.{u + 1} J' J).map (R.cocomplex.d n (n + 1)) =
      (yh ≫ (pushCx J' Φ R).toCycles n (n + 1)) ≫ (pushCx J' Φ R).iCycles (n + 1) := by
    rw [Category.assoc]
    erw [HomologicalComplex.toCycles_i]
    rfl
  refine (congrArg (homFreeSheafEquiv J' V _) e1).trans ?_
  erw [homFreeSheafEquiv_comp, homFreeSheafEquiv_comp, hy]
  rw [← homFreeSheafEquiv_naturality, ← homFreeSheafEquiv_comp, Category.assoc]
  erw [HomologicalComplex.liftCycles_i]

/-- The sheafification of `U ↦ Ext^{n+1}(ℤ[Φ U], G)` is the cohomology sheaf of the direct image of an injective resolution. -/
def sheafifyRelHIsoHomology :
    (presheafToSheaf J' Ab.{u + 1}).obj ((relH J Φ (n + 1)).obj G) ≅
      (pushCx J' Φ R).homology (n + 1) :=
  have := isIso_sheafifyHom (J := J') (relHToHomology J' Φ R n)
  asIso (((sheafificationAdjunction J' Ab.{u + 1}).homEquiv _ _).symm (relHToHomology J' Φ R n))

end Generic

variable {X Y : Scheme.{u}} (f : Y ⟶ X) {G : SmallEtaleAbelianSheaf Y}

/-- The higher direct image of positive degree is the cohomology sheaf of the direct image of an injective resolution. -/
def higherDirectImageIsoHomology (R : InjectiveResolution G) (n : ℕ) :
    (higherDirectImage f (n + 1)).obj G ≅
      (((smallEtalePushforward f).mapHomologicalComplex _).obj R.cocomplex).homology (n + 1) :=
  sheafifyRelHIsoHomology (smallEtaleSiteTopology X) (smallEtaleBaseChange f) R n

/-- The higher direct image defined by sheafification is isomorphic to the right derived functor of the direct image, at each sheaf and in each degree. -/
def higherDirectImageIsoRightDerived (G : SmallEtaleAbelianSheaf Y) :
    ∀ q, (higherDirectImage f q).obj G ≅ ((smallEtalePushforward f).rightDerived q).obj G
  | 0 => (higherDirectImageZeroIso f).app G ≪≫
      ((smallEtalePushforward f).rightDerivedZeroIsoSelf).symm.app G
  | n + 1 => higherDirectImageIsoHomology f (injectiveResolution G) n ≪≫
      ((injectiveResolution G).isoRightDerivedObj (smallEtalePushforward f) (n + 1)).symm

end WeilConjectures.Etale


