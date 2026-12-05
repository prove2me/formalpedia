-- Prove2me | solution 1 for WeilConjectures.Etale.HL.lerayModel_truncation_steps
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T18:40:39.493079+00:00
-- url     : https://prove2.me/submissions/ae855054-d47f-4b24-a8ae-3585f9516cca

import Mathlib
import Definitions.hex_9c.hex_aa.Def_WeilConjectures_LerayModelTruncationStepsDefs
import Definitions.hex_3a.hex_20.Def_WeilConjectures_PoincareDuality_FundSuccProjective
import Definitions.hex_a4.hex_21.Def_WeilConjectures_Etale_TruncationShriekCohomologyIsosHeavy
import Theorems.hex_7c.hex_e9.Thm_DerivedCategory_comp_eq_zero_of_isGE_of_isLE_of_ext
import Theorems.hex_b1.hex_11.Thm_WeilConjectures_TraceFormula_Glue_isGE_rightDerivedPlus
import Theorems.hex_b4.hex_9c.Thm_WeilConjectures_PoincareDuality_TraceFK_lerayShriekAb_single_bound
import Theorems.hex_be.hex_11.Thm_WeilConjectures_Etale_HL_topologicalKrullDim_fiber_elemFib_le_one

attribute [local instance] hlTShriekExact

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.HL.lerayModel_truncation_steps`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false

universe w
set_option backward.isDefEq.respectTransparency.types false

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry FiniteFields.Etale Opposite
open WeilConjectures.Etale WeilConjectures.PoincareDuality WeilConjectures.P1Proper.ElemFib
open WeilConjectures.PoincareDuality.FundSucc (hcLerayH)
open WeilConjectures.TraceFormula.Additivity (mapPlus)

attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale

namespace WeilConjectures.Etale.HL.Trunc

def Conj {C : Type*} [Category C] {X Y X' Y' : C} (f : X ⟶ Y) (g : X' ⟶ Y') : Prop :=
  ∃ (U : X ⟶ X') (V : Y' ⟶ Y), f = U ≫ g ≫ V

theorem Conj.trans {C : Type*} [Category C] {X Y X' Y' X'' Y'' : C} {f : X ⟶ Y} {g : X' ⟶ Y'}
    {h : X'' ⟶ Y''} (h₁ : Conj f g) (h₂ : Conj g h) : Conj f h := by
  obtain ⟨U, V, rfl⟩ := h₁
  obtain ⟨U', V', rfl⟩ := h₂
  exact ⟨U ≫ U', V' ≫ V, by simp⟩

theorem Conj.map {C D : Type*} [Category C] [Category D] (Φ : C ⥤ D) {X Y X' Y' : C}
    {f : X ⟶ Y} {g : X' ⟶ Y'} (h : Conj f g) : Conj (Φ.map f) (Φ.map g) := by
  obtain ⟨U, V, rfl⟩ := h
  exact ⟨Φ.map U, Φ.map V, by simp⟩

theorem Conj.ofIso {C D : Type*} [Category C] [Category D] {P Q : C ⥤ D} (α : P ≅ Q) {X Y : C}
    (ψ : X ⟶ Y) : Conj (P.map ψ) (Q.map ψ) :=
  ⟨α.hom.app X, α.inv.app Y, (NatIso.naturality_2 α ψ).symm⟩

theorem ext_kill_of_conj {C : Type*} [Category C] [Abelian C] [HasExt.{w} C] {Z A A' A₀ A₁ : C}
    {f : A ⟶ A'} {φ : A₀ ⟶ A₁} (hc : Conj f φ) (p : ℕ)
    (h : ∀ x : Ext.{w} Z A₀ p, x.comp (Ext.mk₀ φ) (add_zero p) = 0) :
    ∀ x : Ext.{w} Z A p, x.comp (Ext.mk₀ f) (add_zero p) = 0 := by
  obtain ⟨U, V, rfl⟩ := hc
  intro x
  rw [← Ext.mk₀_comp_mk₀, ← Ext.mk₀_comp_mk₀, ← Ext.comp_assoc_of_second_deg_zero,
    ← Ext.comp_assoc_of_second_deg_zero, h, Ext.zero_comp]

section Trunc

variable {C : Type*} [Category C] [Abelian C] [HasDerivedCategory C]

theorem isIso_homology_truncLEι (X : DerivedCategory C) (n q : ℤ) (h : q ≤ n) :
    IsIso ((DerivedCategory.homologyFunctor C q).map
      ((DerivedCategory.TStructure.t.truncLEι n).app X)) := by
  let t := DerivedCategory.TStructure.t (C := C)
  let T := (t.triangleLEGT n).obj X
  have hT : T ∈ distTriang _ := t.triangleLEGT_distinguished n X
  have h3 : ∀ i, i ≤ n → IsZero ((DerivedCategory.homologyFunctor C i).obj ((t.truncGT n).obj X)) :=
    fun i hi ↦ DerivedCategory.isZero_of_isGE _ (n + 1) i (by omega)
  have hmono : Mono ((DerivedCategory.homologyFunctor C q).map T.mor₁) := by
    rw [DerivedCategory.HomologySequence.mono_homologyMap_mor₁_iff T hT (q - 1) q (by omega)]
    exact (h3 (q - 1) (by omega)).eq_of_src _ _
  have hepi : Epi ((DerivedCategory.homologyFunctor C q).map T.mor₁) := by
    rw [DerivedCategory.HomologySequence.epi_homologyMap_mor₁_iff T hT q]
    exact (h3 q h).eq_of_tgt _ _
  exact @isIso_of_mono_of_epi _ _ _ _ _ _ hmono hepi

theorem isIso_homology_truncGTπ (X : DerivedCategory C) (n q : ℤ) (h : n < q) :
    IsIso ((DerivedCategory.homologyFunctor C q).map
      ((DerivedCategory.TStructure.t.truncGTπ n).app X)) := by
  let t := DerivedCategory.TStructure.t (C := C)
  let T := (t.triangleLEGT n).obj X
  have hT : T ∈ distTriang _ := t.triangleLEGT_distinguished n X
  have h1 : ∀ i, n < i → IsZero ((DerivedCategory.homologyFunctor C i).obj ((t.truncLE n).obj X)) :=
    fun i hi ↦ DerivedCategory.isZero_of_isLE _ n i hi
  have hmono : Mono ((DerivedCategory.homologyFunctor C q).map T.mor₂) := by
    rw [DerivedCategory.HomologySequence.mono_homologyMap_mor₂_iff T hT q]
    exact (h1 q h).eq_of_src _ _
  have hepi : Epi ((DerivedCategory.homologyFunctor C q).map T.mor₂) := by
    rw [DerivedCategory.HomologySequence.epi_homologyMap_mor₂_iff T hT q (q + 1) rfl]
    exact (h1 (q + 1) (by omega)).eq_of_tgt _ _
  exact @isIso_of_mono_of_epi _ _ _ _ _ _ hmono hepi

theorem conj_truncLE {X Y : DerivedCategory C} (f : X ⟶ Y) (n q : ℤ) (h : q ≤ n) :
    Conj ((DerivedCategory.homologyFunctor C q).map
      ((DerivedCategory.TStructure.t.truncLE n).map f))
      ((DerivedCategory.homologyFunctor C q).map f) := by
  let H := DerivedCategory.homologyFunctor C q
  let ι := DerivedCategory.TStructure.t.truncLEι (C := DerivedCategory C) n
  have := isIso_homology_truncLEι Y n q h
  refine ⟨H.map (ι.app X), inv (H.map (ι.app Y)), ?_⟩
  have hn : (DerivedCategory.TStructure.t.truncLE n).map f ≫ ι.app Y = ι.app X ≫ f := by
    simpa using ι.naturality f
  rw [← Category.assoc, IsIso.eq_comp_inv, ← H.map_comp, ← H.map_comp, hn]

theorem conj_truncGT {X Y : DerivedCategory C} (f : X ⟶ Y) (n q : ℤ) (h : n < q) :
    Conj ((DerivedCategory.homologyFunctor C q).map
      ((DerivedCategory.TStructure.t.truncGT n).map f))
      ((DerivedCategory.homologyFunctor C q).map f) := by
  let H := DerivedCategory.homologyFunctor C q
  let π := DerivedCategory.TStructure.t.truncGTπ (C := DerivedCategory C) n
  have := isIso_homology_truncGTπ X n q h
  refine ⟨inv (H.map (π.app X)), H.map (π.app Y), ?_⟩
  have hn : π.app X ≫ (DerivedCategory.TStructure.t.truncGT n).map f = f ≫ π.app Y := by
    simp [(π.naturality f).symm]
  rw [IsIso.eq_inv_comp, ← H.map_comp, ← H.map_comp, hn]

end Trunc

def singleMapPlusIso {C₁ C₂ : Type*} [Category C₁] [Category C₂] [Abelian C₁] [Abelian C₂]
    [HasDerivedCategory C₁] [HasDerivedCategory C₂] (Φ : C₁ ⥤ C₂) [Φ.Additive]
    [PreservesFiniteLimits Φ] [PreservesFiniteColimits Φ] :
    DerivedCategory.Plus.singleFunctor C₁ 0 ⋙ mapPlus Φ ≅
      Φ ⋙ DerivedCategory.Plus.singleFunctor C₂ 0 :=
  ((ObjectProperty.fullyFaithfulι _).whiskeringRight _).preimageIso
    (Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft _ (WeilConjectures.TraceFormula.Additivity.mapPlusιIso Φ) ≪≫
      (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight (DerivedCategory.Plus.singleFunctorιIso C₁ 0) _ ≪≫
      Φ.mapDerivedCategorySingleFunctor 0 ≪≫
      Functor.isoWhiskerLeft Φ (DerivedCategory.Plus.singleFunctorιIso C₂ 0).symm ≪≫
      (Functor.associator _ _ _).symm)

theorem clause {Sb : Scheme.{0}} (q : ℕ) {Y Y' : DerivedCategory (SmallEtaleAbelianSheaf Sb)}
    (φ : Y ⟶ Y') [Y.IsGE q] [Y.IsLE q] [Y'.IsGE q] [Y'.IsLE q]
    {A₀ A₁ : SmallEtaleAbelianSheaf Sb} (φ₀ : A₀ ⟶ A₁)
    (hc : Conj ((DerivedCategory.homologyFunctor _ q).map φ) φ₀) (r : ℕ)
    (hyp : ∀ p, p + q = r → ∀ x : SmallEtaleCohomology Sb A₀ p,
      x.comp (Ext.mk₀ φ₀) (add_zero p) = 0) :
    (hcLerayH Sb r).map φ = 0 := by
  have key := DerivedCategory.comp_eq_zero_of_isGE_of_isLE_of_ext φ q (FundSucc.zSh Sb) r
    (fun p hp ↦ ext_kill_of_conj hc p (hyp p hp))
  ext x
  exact key x

end WeilConjectures.Etale.HL.Trunc

open WeilConjectures.Etale.HL.Trunc in
open WeilConjectures WeilConjectures.Etale WeilConjectures.Etale.HL in

/-- The truncation steps of the Leray model -/
theorem _root_.solution (ℓ : ℕ) {K : Type} [Field K]
    [IsAlgClosed K] (hℓ : (ℓ : K) ≠ 0) {B : Type} [CommRing B] [Algebra K B]
    [Algebra.FiniteType K B] (D : ElemFibData B) {W : Scheme.{0}} (e : W ⟶ D.X)
    [IsOpenImmersion e] {Sb Zs : Scheme.{0}} (iS : Zs ⟶ Sb) [IsClosedImmersion iS]
    (eS : Spec (.of B) ⟶ (openCompl iS).toScheme) [IsIso eS] :
    let E : SmallEtaleAbelianSheaf W ⥤ DerivedCategory (SmallEtaleAbelianSheaf Sb) :=
      DerivedCategory.Plus.singleFunctor (SmallEtaleAbelianSheaf W) 0 ⋙
        FundSucc.LC.lerayShriekAb e D.f ⋙ mapPlus (shriek (eS ≫ jCompl iS)) ⋙
          DerivedCategory.Plus.ι
    ∀ {F G : SmallEtaleAbelianSheaf W} (ψ : F ⟶ G), (∃ N : ℕ, (ℓ ^ N) • 𝟙 F = 0) →
      (∃ N : ℕ, (ℓ ^ N) • 𝟙 G = 0) → ∀ r : ℕ,
        ((∀ p, p + 2 = r → hcMap iS ((shriek eS).map ((RfShriek.higher e D.f 2).map ψ)) p = 0) →
          (hcLerayH Sb r).map ((DerivedCategory.TStructure.t.truncGT 1).map
            ((DerivedCategory.TStructure.t.truncGT 0).map (E.map ψ))) = 0) ∧
        ((∀ p, p + 1 = r → hcMap iS ((shriek eS).map ((RfShriek.higher e D.f 1).map ψ)) p = 0) →
          (hcLerayH Sb r).map ((DerivedCategory.TStructure.t.truncLE 1).map
            ((DerivedCategory.TStructure.t.truncGT 0).map (E.map ψ))) = 0) ∧
        ((∀ p, p + 0 = r → hcMap iS ((shriek eS).map ((RfShriek.higher e D.f 0).map ψ)) p = 0) →
          (hcLerayH Sb r).map ((DerivedCategory.TStructure.t.truncLE 0).map (E.map ψ)) = 0) := by

  intro E F G ψ hF hG r
  let t := DerivedCategory.TStructure.t (C := SmallEtaleAbelianSheaf Sb)
  let k := eS ≫ jCompl iS
  have : IsNoetherianRing B := Algebra.FiniteType.isNoetherianRing K B
  have hunit : IsUnit (ℓ : Γ(Spec (.of B), ⊤)) := by
    have hK : IsUnit (ℓ : K) := hℓ.isUnit
    have := hK.map ((Scheme.ΓSpecIso (CommRingCat.of B)).inv.hom.comp (algebraMap K B))
    simpa using this
  have hd : ∀ s : Spec (CommRingCat.of B),
      topologicalKrullDim ↥((e ≫ D.f).base ⁻¹' {s}) ≤ ((1 : ℕ) : WithBot ℕ∞) := by
    intro s
    have := WeilConjectures.Etale.HL.topologicalKrullDim_fiber_elemFib_le_one D e s
    exact_mod_cast this
  let N := singleMapPlusIso (shriek e)
  let L := FundSucc.LC.lerayShriekAb e D.f

  have hα : ∀ q : ℤ, (WeilConjectures.TraceFormula.Additivity.pullPlus (shriek k) ⋙
      DerivedCategory.Plus.homologyFunctor _ q) ≅
      DerivedCategory.Plus.homologyFunctor _ q ⋙ shriek k :=
    fun q ↦ (WeilConjectures.Etale.truncationShriekCohomologyIsos k (𝟙 Sb) q 0).2.1
  have hamp : ∀ X : SmallEtaleAbelianSheaf W, (∃ N : ℕ, (ℓ ^ N) • 𝟙 X = 0) →
      (E.obj X).IsGE 0 ∧ (E.obj X).IsLE 2 := by
    intro X hX
    let LX := L.obj ((DerivedCategory.Plus.singleFunctor _ 0).obj X)
    let eX : LX ≅ (WeilConjectures.TraceFormula.Proj.derivedPush D.f).obj
        ((DerivedCategory.Plus.singleFunctor _ 0).obj ((shriek e).obj X)) :=
      (WeilConjectures.TraceFormula.Proj.derivedPush D.f).mapIso (N.app X)
    have hge : LX.IsGE 0 := by
      have := WeilConjectures.TraceFormula.Glue.isGE_rightDerivedPlus (smallEtalePushforward D.f)
        ((DerivedCategory.Plus.singleFunctor _ 0).obj ((shriek e).obj X)) 0
      exact DerivedCategory.Plus.TStructure.t.isGE_of_iso eX.symm 0
    have hle : LX.IsLE 2 := by
      have := WeilConjectures.PoincareDuality.TraceFK.lerayShriekAb_single_bound (K := K) e D.f
        (WeilConjectures.PoincareDuality.FundSucc.locallyProjective_elemFib K D) 1 ℓ hd hunit X hX 0
      have h' : ((WeilConjectures.TraceFormula.Proj.derivedPush D.f).obj
          ((DerivedCategory.Plus.singleFunctor _ 0).obj ((shriek e).obj X))).IsLE 2 := by
        simpa using this
      exact DerivedCategory.Plus.TStructure.t.isLE_of_iso eX.symm 2
    have hgeι := (DerivedCategory.Plus.isGE_ι_obj_iff LX 0).2 hge
    have hleι := (DerivedCategory.Plus.isLE_ι_obj_iff LX 2).2 hle
    constructor
    · rw [DerivedCategory.isGE_iff]
      intro i hi
      exact ((shriek k).map_isZero (DerivedCategory.isZero_of_isGE _ 0 i hi)).of_iso
        ((hα i).app LX)
    · rw [DerivedCategory.isLE_iff]
      intro i hi
      exact ((shriek k).map_isZero (DerivedCategory.isZero_of_isLE _ 2 i hi)).of_iso
        ((hα i).app LX)
  obtain ⟨hFge, hFle⟩ := hamp F hF
  obtain ⟨hGge, hGle⟩ := hamp G hG

  have hE : ∀ q : ℕ, Conj ((DerivedCategory.homologyFunctor _ q).map (E.map ψ))
      ((shriek (jCompl iS)).map ((shriek eS).map ((RfShriek.higher e D.f q).map ψ))) := by
    intro q
    let Lψ := L.map ((DerivedCategory.Plus.singleFunctor _ 0).map ψ)
    have c1 : Conj ((DerivedCategory.homologyFunctor _ q).map (E.map ψ))
        ((shriek k).map ((DerivedCategory.Plus.homologyFunctor _ q).map Lψ)) :=
      Conj.ofIso (hα q) Lψ
    have c2a : Conj (((DerivedCategory.Plus.singleFunctor _ 0) ⋙ mapPlus (shriek e)).map ψ)
        (((shriek e) ⋙ DerivedCategory.Plus.singleFunctor _ 0).map ψ) := Conj.ofIso N ψ
    have c2b := c2a.map (WeilConjectures.TraceFormula.Proj.derivedPush D.f ⋙
      DerivedCategory.Plus.homologyFunctor _ q)
    have c2c : Conj ((shriek e ⋙ DerivedCategory.Plus.singleFunctor _ 0 ⋙
        WeilConjectures.TraceFormula.Proj.derivedPush D.f ⋙
          DerivedCategory.Plus.homologyFunctor _ (q : ℤ)).map ψ)
        ((RfShriek.higher e D.f q).map ψ) :=
      Conj.ofIso (WeilConjectures.Etale.truncationShriekCohomologyIsos e D.f q q).2.2 ψ
    have c2 : Conj ((DerivedCategory.Plus.homologyFunctor _ q).map Lψ)
        ((RfShriek.higher e D.f q).map ψ) := c2b.trans c2c
    have c3 : Conj ((shriek k).map ((RfShriek.higher e D.f q).map ψ))
        ((shriek (jCompl iS)).map ((shriek eS).map ((RfShriek.higher e D.f q).map ψ))) :=
      Conj.ofIso (shriekCompIso eS (jCompl iS)) _
    exact (c1.trans (c2.map (shriek k))).trans c3

  have hyp : ∀ (q : ℕ), (∀ p, p + q = r →
      hcMap iS ((shriek eS).map ((RfShriek.higher e D.f q).map ψ)) p = 0) →
      ∀ p, p + q = r → ∀ x : SmallEtaleCohomology Sb
        ((shriek (jCompl iS)).obj ((shriek eS).obj ((RfShriek.higher e D.f q).obj F))) p,
        x.comp (Ext.mk₀ ((shriek (jCompl iS)).map ((shriek eS).map
          ((RfShriek.higher e D.f q).map ψ)))) (add_zero p) = 0 := by
    intro q h p hp x
    exact DFunLike.congr_fun (h p hp) x
  refine ⟨fun h₂ ↦ ?_, fun h₁ ↦ ?_, fun h₀ ↦ ?_⟩
  · have i1 : ((t.truncGT 0).obj (E.obj F)).IsLE 2 := inferInstance
    have i2 : ((t.truncGT 0).obj (E.obj G)).IsLE 2 := inferInstance
    have : ((t.truncGT 1).obj ((t.truncGT 0).obj (E.obj F))).IsGE ((2 : ℕ) : ℤ) :=
      t.isGE_truncGT_obj _ 1 _ (by omega)
    have : ((t.truncGT 1).obj ((t.truncGT 0).obj (E.obj G))).IsGE ((2 : ℕ) : ℤ) :=
      t.isGE_truncGT_obj _ 1 _ (by omega)
    have : ((t.truncGT 1).obj ((t.truncGT 0).obj (E.obj F))).IsLE ((2 : ℕ) : ℤ) := inferInstance
    have : ((t.truncGT 1).obj ((t.truncGT 0).obj (E.obj G))).IsLE ((2 : ℕ) : ℤ) := inferInstance
    refine clause 2 _ _ ?_ r (hyp 2 h₂)
    exact ((conj_truncGT _ 1 2 (by omega)).trans (conj_truncGT _ 0 2 (by omega))).trans (hE 2)
  · have : ((t.truncLE 1).obj ((t.truncGT 0).obj (E.obj F))).IsGE ((1 : ℕ) : ℤ) := by
      have : ((t.truncGT 0).obj (E.obj F)).IsGE 1 := t.isGE_truncGT_obj _ 0 _ (by omega)
      exact_mod_cast (inferInstance : ((t.truncLE 1).obj ((t.truncGT 0).obj (E.obj F))).IsGE 1)
    have : ((t.truncLE 1).obj ((t.truncGT 0).obj (E.obj G))).IsGE ((1 : ℕ) : ℤ) := by
      have : ((t.truncGT 0).obj (E.obj G)).IsGE 1 := t.isGE_truncGT_obj _ 0 _ (by omega)
      exact_mod_cast (inferInstance : ((t.truncLE 1).obj ((t.truncGT 0).obj (E.obj G))).IsGE 1)
    have : ((t.truncLE 1).obj ((t.truncGT 0).obj (E.obj F))).IsLE ((1 : ℕ) : ℤ) := by
      exact_mod_cast (inferInstance : ((t.truncLE 1).obj ((t.truncGT 0).obj (E.obj F))).IsLE 1)
    have : ((t.truncLE 1).obj ((t.truncGT 0).obj (E.obj G))).IsLE ((1 : ℕ) : ℤ) := by
      exact_mod_cast (inferInstance : ((t.truncLE 1).obj ((t.truncGT 0).obj (E.obj G))).IsLE 1)
    refine clause 1 _ _ ?_ r (hyp 1 h₁)
    exact ((conj_truncLE _ 1 1 le_rfl).trans (conj_truncGT _ 0 1 (by omega))).trans (hE 1)
  · have : ((t.truncLE 0).obj (E.obj F)).IsGE ((0 : ℕ) : ℤ) := by
      exact_mod_cast (inferInstance : ((t.truncLE 0).obj (E.obj F)).IsGE 0)
    have : ((t.truncLE 0).obj (E.obj G)).IsGE ((0 : ℕ) : ℤ) := by
      exact_mod_cast (inferInstance : ((t.truncLE 0).obj (E.obj G)).IsGE 0)
    have : ((t.truncLE 0).obj (E.obj F)).IsLE ((0 : ℕ) : ℤ) := by
      exact_mod_cast (inferInstance : ((t.truncLE 0).obj (E.obj F)).IsLE 0)
    have : ((t.truncLE 0).obj (E.obj G)).IsLE ((0 : ℕ) : ℤ) := by
      exact_mod_cast (inferInstance : ((t.truncLE 0).obj (E.obj G)).IsLE 0)
    refine clause 0 _ _ ?_ r (hyp 0 h₀)
    exact (conj_truncLE _ 0 0 le_rfl).trans (hE 0)
end

end
