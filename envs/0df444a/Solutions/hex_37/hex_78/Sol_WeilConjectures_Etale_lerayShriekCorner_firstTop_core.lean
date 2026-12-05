-- Prove2me | solution 1 for WeilConjectures.Etale.lerayShriekCorner_firstTop_core
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-04T03:48:38.617292+00:00
-- url     : https://prove2.me/submissions/83b633a2-f67b-4fcb-bc84-0b0373c2c3a6

import Mathlib
import Theorems.hex_4e.hex_d0.Thm_WeilConjectures_Etale_lerayLevelDiagram_comp_homology_single_deg
import Theorems.hex_5c.hex_80.Thm_WeilConjectures_Etale_lerayProjectiveCompositionNatIso_cocycle
import Theorems.hex_10.hex_09.Thm_WeilConjectures_Etale_lerayProjectiveEdgeNatIso_app
import Theorems.hex_6d.hex_e7.Thm_WeilConjectures_Etale_lerayProjectiveEdgeNatIso_crossNat
import Theorems.hex_9e.hex_88.Thm_WeilConjectures_Etale_lerayShriekAb_single_torsion
import Theorems.hex_f1.hex_b1.Thm_WeilConjectures_Etale_lerayShriekCorner_firstTop_twoStep
import Theorems.hex_ab.hex_f1.Thm_WeilConjectures_Etale_lerayShriekCorner_firstTop_unit
import Theorems.hex_37.hex_cb.Thm_WeilConjectures_Etale_lerayShriekTopReadNatIso_crossNatural

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.lerayShriekCorner_firstTop_core`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale
open WeilConjectures.TraceFormula.Additivity (LocallyProjective)
open WeilConjectures.TraceFormula.Additivity (pullPlus)
open WeilConjectures.TraceFormula.Proj (derivedPush)
open WeilConjectures.PoincareDuality.TraceFK (lerayShriekAb LerayLevelDiagram lerayProjectiveEdgeNatIso lerayProjectiveCompositionNatIso lerayShriekTopReadNatIso exactPlusSingleNatIso exactPlusHomologyNatIso shriekHigherNatIso derivedShriekHigher)

local notation "Hp" => DerivedCategory.Plus.homologyFunctor
local notation "Sp" => DerivedCategory.Plus.singleFunctor

namespace WeilConjectures.Etale

attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale

attribute [local instance] WeilConjectures.Etale.s1ShriekLimits

private theorem s1_core {𝒮 𝒴 : Type*} [Category* 𝒮] [Category* 𝒴] (CF DK : 𝒴 ⥤ 𝒮) (β : CF ⟶ DK)
    {A1 A2 A3 A4 A5 A6 A8 A8' A10 M1 N2 N3 B2o B4o P3 : 𝒮} {y1 y2 y3 y4 k0 z0 m3 m4 : 𝒴}
    (τ1 : A1 ⟶ A2) (Ed1 : A2 ⟶ A3) (B1 : A3 ⟶ A4) (τ2 : A4 ⟶ A5) (U1 : A5 ⟶ A6) (τ3 : A6 ⟶ A8)
    (Ed2' : A8 ⟶ CF.obj z0) (B2 : CF.obj z0 ⟶ A10) (τ4 : A10 ⟶ DK.obj z0)
    (τ5 : A1 ⟶ B2o) (Ed3 : B2o ⟶ CF.obj y1) (B3 : CF.obj y1 ⟶ B4o) (τ6 : B4o ⟶ DK.obj y1)
    (τ7 : y1 ⟶ y2) (Ed4 : y2 ⟶ y3) (B4 : y3 ⟶ y4) (τ8 : y4 ⟶ k0) (U4 : k0 ⟶ z0)
    (c1' : A2 ⟶ M1) (TR1 : M1 ⟶ A3) (τ3' : A5 ⟶ A8') (Ed2K : A8' ⟶ CF.obj k0) (Zt : k0 ⟶ y3)
    (τt : M1 ⟶ N2) (Ed2L : N2 ⟶ CF.obj m3) (c2' : N2 ⟶ N3) (TRwL : N3 ⟶ CF.obj m3) (τa : m3 ⟶ m4)
    (TRaL : m4 ⟶ y3) (c3' : B2o ⟶ P3) (TRw3 : P3 ⟶ CF.obj y1) (c4'' : P3 ⟶ N3) (Hc4 : y1 ⟶ m3) (c4' : y2 ⟶ m4)
    (h1 : Ed1 = c1' ≫ TR1) (h2 : U1 ≫ τ3 ≫ Ed2' = τ3' ≫ Ed2K ≫ CF.map U4)
    (h3 : TR1 ≫ B1 ≫ τ2 ≫ τ3' ≫ Ed2K ≫ CF.map Zt = τt ≫ Ed2L ≫ CF.map (τa ≫ TRaL))
    (h4 : Ed2L = c2' ≫ TRwL) (h6 : τ1 ≫ c1' ≫ τt ≫ c2' = τ5 ≫ c3' ≫ c4'')
    (h7 : Ed3 = c3' ≫ TRw3) (h8 : Ed4 = c4' ≫ TRaL) (h7' : τ7 ≫ c4' = Hc4 ≫ τa)
    (h5n : TRw3 ≫ CF.map Hc4 = c4'' ≫ TRwL) (hZ : Zt ≫ B4 ≫ τ8 = 𝟙 k0)
    (hβ3 : B3 ≫ τ6 = β.app y1) (hβ2 : B2 ≫ τ4 = β.app z0) :
    τ1 ≫ Ed1 ≫ B1 ≫ τ2 ≫ U1 ≫ τ3 ≫ Ed2' ≫ B2 ≫ τ4 =
      τ5 ≫ Ed3 ≫ B3 ≫ τ6 ≫ DK.map (τ7 ≫ Ed4 ≫ B4 ≫ τ8 ≫ U4) := by
  subst h1 h4 h7 h8
  simp only [Category.assoc] at h3 h6 h5n h7' ⊢
  have hβn := β.naturality (τ7 ≫ c4' ≫ TRaL ≫ B4 ≫ τ8 ≫ U4)
  have hU : CF.map U4 = CF.map Zt ≫ CF.map (B4 ≫ τ8 ≫ U4) := by
    rw [← CF.map_comp, reassoc_of% hZ]
  rw [hβ2, reassoc_of% hβ3, ← hβn, reassoc_of% h2, hU]
  simp only [Category.assoc]
  rw [reassoc_of% h3]
  simp only [CF.map_comp, Category.assoc]
  rw [← CF.map_comp_assoc τ7 c4', h7', CF.map_comp_assoc, reassoc_of% h5n, ← reassoc_of% h6]

set_option backward.isDefEq.respectTransparency.types false in
private lemma shriek_isLE {X P : Scheme.{0}} (j : X ⟶ P) [IsOpenImmersion j]
    (L : DerivedCategory.Plus (SmallEtaleAbelianSheaf X)) (e : ℤ) [L.IsLE e] :
    ((pullPlus (shriek j)).obj L).IsLE e := by
  let M := (pullPlus (shriek j)).obj L
  apply (M.isLE_ι_obj_iff e).1
  rw [DerivedCategory.isLE_iff]
  intro i hi
  exact ((shriek j).map_isZero (DerivedCategory.Plus.isZero_homology_of_isLE L e i hi)).of_iso
    ((exactPlusHomologyNatIso (shriek j) i).app L)

private lemma tors_map {𝒞 𝒟 : Type*} [Category* 𝒞] [Category* 𝒟] [Preadditive 𝒞] [Preadditive 𝒟]
    (F : 𝒞 ⥤ 𝒟) [F.Additive] {A : 𝒞} {n : ℕ} (h : n • 𝟙 A = 0) : n • 𝟙 (F.obj A) = 0 := by
  rw [← F.map_id, ← F.map_nsmul, h, F.map_zero]

private lemma tors_iso {𝒞 : Type*} [Category* 𝒞] [Preadditive 𝒞] {A B : 𝒞} (e : A ≅ B) {n : ℕ}
    (h : n • 𝟙 B = 0) : n • 𝟙 A = 0 := by
  have h' : e.hom ≫ (n • 𝟙 B) ≫ e.inv = n • 𝟙 A := by
    rw [Preadditive.nsmul_comp, Preadditive.comp_nsmul, Category.id_comp, Iso.hom_inv_id]
  rw [← h', h, Limits.zero_comp, Limits.comp_zero]

private lemma hp_shift {𝒜 : Type*} [Category* 𝒜] [Abelian 𝒜] [HasDerivedCategory 𝒜] {m n : ℤ} (h : m = n)
    {A B : DerivedCategory.Plus 𝒜} (g : A ⟶ B) :
    (Hp 𝒜 m).map g ≫ eqToHom (by rw [h]) = eqToHom (by rw [h]) ≫ (Hp 𝒜 n).map g := by
  subst h
  simp

set_option backward.isDefEq.respectTransparency.types false in

private def kRead {Y Q S : Scheme.{0}} (k : Y ⟶ Q) [IsOpenImmersion k] (q : Q ⟶ S) (n m : ℤ) (h : n = m) :
    shriek k ⋙ Sp _ 0 ⋙ derivedPush q ⋙ Hp (SmallEtaleAbelianSheaf S) n ⟶ derivedShriekHigher k q m := by
  subst h
  exact Functor.whiskerRight (exactPlusSingleNatIso (shriek k) 0).inv (derivedPush q ⋙ Hp _ n)

set_option backward.isDefEq.respectTransparency.types false in
private lemma kRead_app {Y Q S : Scheme.{0}} (k : Y ⟶ Q) [IsOpenImmersion k] (q : Q ⟶ S) (n m : ℤ) (h : n = m)
    (y : SmallEtaleAbelianSheaf Y) :
    (kRead k q n m h).app y = (derivedPush q ⋙ Hp _ n).map ((exactPlusSingleNatIso (shriek k) 0).inv.app y) ≫
      eqToHom (by subst h; rfl) := by
  subst h
  simp [kRead]

private lemma chain2 {𝒞 : Type*} [Category* 𝒞] {a b c d f : 𝒞} {U : a ⟶ b} {τ : b ⟶ c} {Ed' : c ⟶ f}
    {τ' : a ⟶ d} {Hf : d ⟶ c} {g : 𝒞} {EdK : d ⟶ g} {Cf : g ⟶ f}
    (hs : U ≫ τ = τ' ≫ Hf) (hc : EdK ≫ Cf = Hf ≫ Ed') : U ≫ τ ≫ Ed' = τ' ≫ EdK ≫ Cf := by
  rw [reassoc_of% hs, ← hc]

private lemma h6_full {𝒟 𝒳 𝒴₁ 𝒴₂ 𝒵 𝒮' : Type*} [Category* 𝒟] [Category* 𝒳] [Category* 𝒴₁] [Category* 𝒴₂]
    [Category* 𝒵] [Category* 𝒮'] (E : 𝒟 ⥤ 𝒳) (A : 𝒳 ⥤ 𝒴₁) (L13 : 𝒴₁ ⥤ 𝒵) (Lj : 𝒳 ⥤ 𝒵) (B : 𝒴₁ ⥤ 𝒴₂)
    (C : 𝒴₂ ⥤ 𝒵) (L12 : 𝒳 ⥤ 𝒴₂)
    (I1 : E ⋙ Lj ≅ E ⋙ A ⋙ L13) (I2 : (E ⋙ A) ⋙ L13 ≅ (E ⋙ A) ⋙ B ⋙ C)
    (I3 : E ⋙ Lj ≅ E ⋙ L12 ⋙ C) (I4 : E ⋙ L12 ≅ E ⋙ A ⋙ B)
    (hcoc : I1 ≪≫ (Functor.associator E A L13).symm ≪≫ I2 =
      I3 ≪≫ (Functor.associator E L12 C).symm ≪≫ Functor.isoWhiskerRight (I4 ≪≫ (Functor.associator E A B).symm) C ≪≫
        Functor.associator (E ⋙ A) B C)
    (Hm Hn : 𝒵 ⥤ 𝒮') (hH : Hm = Hn) (Zf : ℕ → 𝒮') (N : ℕ) (x : 𝒟)
    (p1 : Zf (N + 0) = Hm.obj (Lj.obj (E.obj x))) (p5 : Zf N = Hn.obj (Lj.obj (E.obj x)))
    (pt : Hm.obj (L13.obj ((E ⋙ A).obj x)) = Hn.obj (L13.obj ((E ⋙ A).obj x))) :
    eqToHom p1 ≫ Hm.map (I1.hom.app x) ≫ eqToHom pt ≫ Hn.map (I2.hom.app x) =
      eqToHom p5 ≫ Hn.map (I3.hom.app x) ≫ Hn.map (C.map (I4.hom.app x)) := by
  have hc := congrArg (fun φ ↦ φ.hom.app x) hcoc
  simp only [Iso.trans_hom, NatTrans.comp_app, Iso.symm_hom, Functor.associator_inv_app,
    Functor.associator_hom_app, Functor.isoWhiskerRight_hom, Functor.whiskerRight_app, Category.id_comp,
    Category.comp_id, Functor.map_comp] at hc
  subst hH
  simp only [eqToHom_refl, Category.id_comp, eqToHom_trans_assoc]
  rw [← Functor.map_comp, ← Functor.map_comp, hc]

private lemma rs_h7 {𝒜 : Type*} [Category* 𝒜] [Abelian 𝒜] [HasDerivedCategory 𝒜] (k1 k2 : ℤ) (hk : k1 = k2)
    {U V : DerivedCategory.Plus 𝒜} (g : U ⟶ V) (e : (Hp 𝒜 k1).obj U ⟶ (Hp 𝒜 k2).obj U)
    (he : e = eqToHom (by rw [hk])) (t : (Hp 𝒜 k1).obj V ⟶ (Hp 𝒜 k2).obj V) (ht : t = eqToHom (by rw [hk])) :
    e ≫ (Hp 𝒜 k2).map g = (Hp 𝒜 k1).map g ≫ t := by
  subst hk he ht; simp

set_option backward.isDefEq.respectTransparency.types false in

/-- Central identity of the four Leray corners in degrees $(e,0,d)$ -/
theorem _root_.solution {K : Type} [Field K] [PerfectField K]
    {X T E S P M₁ Q₁ M₂ Q M₃ : Scheme.{0}} (w : S ⟶ Spec (.of K))
    (j : X ⟶ P) [IsOpenImmersion j] (p : P ⟶ S) [IsProper p]
    (i₁ : X ⟶ M₁) [IsOpenImmersion i₁] (r₁ : M₁ ⟶ T) [IsProper r₁]
    (k₁ : T ⟶ Q₁) [IsOpenImmersion k₁] (q₁ : Q₁ ⟶ S) [IsProper q₁]
    (i₂ : T ⟶ M₂) [IsOpenImmersion i₂] (r₂ : M₂ ⟶ E) [IsProper r₂]
    (k : E ⟶ Q) [IsOpenImmersion k] (q : Q ⟶ S) [IsProper q]
    (i₃ : X ⟶ M₃) [IsOpenImmersion i₃] (r₃ : M₃ ⟶ E) [IsProper r₃]
    [LocallyOfFiniteType (p ≫ w)] [LocallyOfFiniteType (q₁ ≫ w)] [LocallyOfFiniteType (q ≫ w)]
    [TopologicalSpace.NoetherianSpace X] [TopologicalSpace.NoetherianSpace T]
    [IsLocallyNoetherian S] [IsLocallyNoetherian E]
    (hp : LocallyProjective K p) (hr₁ : LocallyProjective K r₁) (hq₁ : LocallyProjective K q₁)
    (hr₂ : LocallyProjective K r₂) (hq : LocallyProjective K q) (hr₃ : LocallyProjective K r₃)
    (h₁ : j ≫ p = ((i₁ ≫ r₁) ≫ k₁) ≫ q₁) (h₂ : k₁ ≫ q₁ = ((i₂ ≫ r₂) ≫ k) ≫ q)
    (h₃ : j ≫ p = ((i₃ ≫ r₃) ≫ k) ≫ q) (h₄ : i₃ ≫ r₃ = ((i₁ ≫ r₁) ≫ i₂) ≫ r₂) (d e ℓ : ℕ)
    (hd₁ : ∀ s : S, topologicalKrullDim ↥((k₁ ≫ q₁).base ⁻¹' {s}) ≤ d)
    (hd : ∀ s : S, topologicalKrullDim ↥((k ≫ q).base ⁻¹' {s}) ≤ d)
    (he₂ : ∀ s : E, topologicalKrullDim ↥((i₂ ≫ r₂).base ⁻¹' {s}) ≤ 0)
    (hS : IsUnit (ℓ : Γ(S, ⊤))) (hE : IsUnit (ℓ : Γ(E, ⊤)))
    {D : Type*} [Category* D] (G : D ⥤ SmallEtaleAbelianSheaf X)
    (hG : LerayLevelDiagram (G ⋙ Sp (SmallEtaleAbelianSheaf X) 0))
    (hG' : LerayLevelDiagram ((G ⋙ RfShriek.higher i₁ r₁ (2 * e)) ⋙ Sp (SmallEtaleAbelianSheaf T) 0))
    [∀ x, ((lerayShriekAb i₁ r₁).obj ((G ⋙ Sp _ 0).obj x)).IsLE ((2 * e : ℕ) : ℤ)]
    [∀ x, ((lerayShriekAb i₂ r₂).obj (((G ⋙ RfShriek.higher i₁ r₁ (2 * e)) ⋙ Sp _ 0).obj x)).IsLE
      ((2 * 0 : ℕ) : ℤ)]
    [∀ x, ((lerayShriekAb i₃ r₃).obj ((G ⋙ Sp _ 0).obj x)).IsLE ((2 * e : ℕ) : ℤ)]
    (ht₁ : ∀ (x : D) (a : ℤ), ∃ N : ℕ, (ℓ ^ N) • 𝟙 ((Hp _ a).obj
      ((lerayShriekAb i₁ r₁).obj ((G ⋙ Sp _ 0).obj x))) = 0)
    (ht₂ : ∀ (x : D) (a : ℤ), ∃ N : ℕ, (ℓ ^ N) • 𝟙 ((Hp _ a).obj
      ((lerayShriekAb i₂ r₂).obj (((G ⋙ RfShriek.higher i₁ r₁ (2 * e)) ⋙ Sp _ 0).obj x))) = 0)
    (ht₃ : ∀ (x : D) (a : ℤ), ∃ N : ℕ, (ℓ ^ N) • 𝟙 ((Hp _ a).obj
      ((lerayShriekAb i₃ r₃).obj ((G ⋙ Sp _ 0).obj x))) = 0)  (x : D) :
    eqToHom (congrArg (fun n ↦ (Hp (SmallEtaleAbelianSheaf S) n).obj ((lerayShriekAb j p).obj ((G ⋙ Sp _ 0).obj x))) (by push_cast; ring : (((2 * (d + e) : ℕ) : ℤ)) = ((2 * e : ℕ) : ℤ) + 2 * (d : ℤ))) ≫
      (lerayProjectiveEdgeNatIso w j p k₁ q₁ i₁ r₁ hp hq₁ hr₁ h₁ d (2 * e) ℓ hd₁ hS (G ⋙ Sp _ 0) hG ht₁).hom.app x ≫
      (derivedPush q₁ ⋙ Hp _ (2 * (d : ℤ))).map ((exactPlusSingleNatIso (shriek k₁) 0).inv.app ((Hp _ ((2 * e : ℕ) : ℤ)).obj ((lerayShriekAb i₁ r₁).obj ((G ⋙ Sp _ 0).obj x)))) ≫
      eqToHom (congrArg (fun n ↦ (Hp (SmallEtaleAbelianSheaf S) n).obj ((derivedPush q₁).obj ((pullPlus (shriek k₁)).obj ((Sp _ 0).obj ((Hp _ ((2 * e : ℕ) : ℤ)).obj ((lerayShriekAb i₁ r₁).obj ((G ⋙ Sp _ 0).obj x))))))) (by push_cast; ring : 2 * (d : ℤ) = ((2 * d : ℕ) : ℤ))) ≫
      (derivedShriekHigher k₁ q₁ ((2 * d : ℕ) : ℤ)).map ((shriekHigherNatIso i₁ r₁ (2 * e)).hom.app (G.obj x)) ≫
      eqToHom (congrArg (fun n ↦ (Hp (SmallEtaleAbelianSheaf S) n).obj ((lerayShriekAb k₁ q₁).obj (((G ⋙ RfShriek.higher i₁ r₁ (2 * e)) ⋙ Sp _ 0).obj x))) (by push_cast; ring : (((2 * (d + 0) : ℕ) : ℤ)) = ((2 * 0 : ℕ) : ℤ) + 2 * (d : ℤ))) ≫
      (lerayProjectiveEdgeNatIso w k₁ q₁ k q i₂ r₂ hq₁ hq hr₂ h₂ d (2 * 0) ℓ hd hS ((G ⋙ RfShriek.higher i₁ r₁ (2 * e)) ⋙ Sp _ 0) hG' ht₂).hom.app x ≫
      (derivedPush q ⋙ Hp _ (2 * (d : ℤ))).map ((exactPlusSingleNatIso (shriek k) 0).inv.app ((Hp _ ((2 * 0 : ℕ) : ℤ)).obj ((lerayShriekAb i₂ r₂).obj (((G ⋙ RfShriek.higher i₁ r₁ (2 * e)) ⋙ Sp _ 0).obj x)))) ≫
      eqToHom (congrArg (fun n ↦ (Hp (SmallEtaleAbelianSheaf S) n).obj ((derivedPush q).obj ((pullPlus (shriek k)).obj ((Sp _ 0).obj ((Hp _ ((2 * 0 : ℕ) : ℤ)).obj ((lerayShriekAb i₂ r₂).obj (((G ⋙ RfShriek.higher i₁ r₁ (2 * e)) ⋙ Sp _ 0).obj x))))))) (by push_cast; ring : 2 * (d : ℤ) = ((2 * d : ℕ) : ℤ))) =
    eqToHom (congrArg (fun n ↦ (Hp (SmallEtaleAbelianSheaf S) n).obj ((lerayShriekAb j p).obj ((G ⋙ Sp _ 0).obj x))) (by push_cast; ring : (((2 * (d + e) : ℕ) : ℤ)) = ((2 * e : ℕ) : ℤ) + 2 * (d : ℤ))) ≫
      (lerayProjectiveEdgeNatIso w j p k q i₃ r₃ hp hq hr₃ h₃ d (2 * e) ℓ hd hS (G ⋙ Sp _ 0) hG ht₃).hom.app x ≫
      (derivedPush q ⋙ Hp _ (2 * (d : ℤ))).map ((exactPlusSingleNatIso (shriek k) 0).inv.app ((Hp _ ((2 * e : ℕ) : ℤ)).obj ((lerayShriekAb i₃ r₃).obj ((G ⋙ Sp _ 0).obj x)))) ≫
      eqToHom (congrArg (fun n ↦ (Hp (SmallEtaleAbelianSheaf S) n).obj ((derivedPush q).obj ((pullPlus (shriek k)).obj ((Sp _ 0).obj ((Hp _ ((2 * e : ℕ) : ℤ)).obj ((lerayShriekAb i₃ r₃).obj ((G ⋙ Sp _ 0).obj x))))))) (by push_cast; ring : 2 * (d : ℤ) = ((2 * d : ℕ) : ℤ))) ≫
      (derivedShriekHigher k q ((2 * d : ℕ) : ℤ)).map
        ((eqToHom (congrArg (fun n : ℕ ↦ (derivedShriekHigher i₃ r₃ (n : ℤ)).obj (G.obj x)) (by ring : 2 * e = 2 * (0 + e))) ≫
          eqToHom (congrArg (fun n ↦ (Hp (SmallEtaleAbelianSheaf E) n).obj ((lerayShriekAb i₃ r₃).obj ((G ⋙ Sp _ 0).obj x))) (by push_cast; ring : (((2 * ((0 : ℕ) + e) : ℕ) : ℤ)) = ((2 * e : ℕ) : ℤ) + 2 * ((0 : ℕ) : ℤ)))) ≫
          (lerayProjectiveEdgeNatIso (k ≫ q ≫ w) i₃ r₃ i₂ r₂ i₁ r₁ hr₃ hr₂ hr₁ h₄ (0 : ℕ) (2 * e) ℓ he₂ hE (G ⋙ Sp _ 0) hG ht₁).hom.app x ≫
          (derivedPush r₂ ⋙ Hp _ (2 * ((0 : ℕ) : ℤ))).map ((exactPlusSingleNatIso (shriek i₂) 0).inv.app ((Hp _ ((2 * e : ℕ) : ℤ)).obj ((lerayShriekAb i₁ r₁).obj ((G ⋙ Sp _ 0).obj x)))) ≫
          eqToHom (congrArg (fun n ↦ (Hp (SmallEtaleAbelianSheaf E) n).obj ((derivedPush r₂).obj ((pullPlus (shriek i₂)).obj ((Sp _ 0).obj ((Hp _ ((2 * e : ℕ) : ℤ)).obj ((lerayShriekAb i₁ r₁).obj ((G ⋙ Sp _ 0).obj x))))))) (by simp : 2 * ((0 : ℕ) : ℤ) = ((2 * (0 : ℕ) : ℕ) : ℤ))) ≫
          (derivedShriekHigher i₂ r₂ ((2 * (0 : ℕ) : ℕ) : ℤ)).map ((shriekHigherNatIso i₁ r₁ (2 * e)).hom.app (G.obj x))) := by
  haveI iL : ∀ x, (((G ⋙ Sp (SmallEtaleAbelianSheaf X) 0) ⋙ lerayShriekAb i₁ r₁).obj x).IsLE ((2 * e : ℕ) : ℤ) := fun x ↦
    inferInstanceAs (((lerayShriekAb i₁ r₁).obj ((G ⋙ Sp (SmallEtaleAbelianSheaf X) 0).obj x)).IsLE _)
  haveI iLi : ∀ x, ((((G ⋙ Sp (SmallEtaleAbelianSheaf X) 0) ⋙ lerayShriekAb i₁ r₁) ⋙ pullPlus (shriek i₂)).obj x).IsLE ((2 * e : ℕ) : ℤ) := fun x ↦ shriek_isLE i₂ _ _
  haveI iLk : ∀ x, ((((G ⋙ Sp (SmallEtaleAbelianSheaf X) 0) ⋙ lerayShriekAb i₁ r₁) ⋙ pullPlus (shriek k₁)).obj x).IsLE ((2 * e : ℕ) : ℤ) := fun x ↦ shriek_isLE k₁ _ _
  haveI i3 : ∀ x, (((G ⋙ Sp (SmallEtaleAbelianSheaf X) 0) ⋙ lerayShriekAb i₃ r₃).obj x).IsLE ((2 * e : ℕ) : ℤ) := fun x ↦
    inferInstanceAs (((lerayShriekAb i₃ r₃).obj ((G ⋙ Sp (SmallEtaleAbelianSheaf X) 0).obj x)).IsLE _)
  haveI i3k : ∀ x, ((((G ⋙ Sp (SmallEtaleAbelianSheaf X) 0) ⋙ lerayShriekAb i₃ r₃) ⋙ pullPlus (shriek k)).obj x).IsLE ((2 * e : ℕ) : ℤ) :=
    fun x ↦ shriek_isLE k _ _
  haveI iR : ∀ x, ((lerayShriekAb i₂ r₂).obj (((G ⋙ Sp (SmallEtaleAbelianSheaf X) 0) ⋙ lerayShriekAb i₁ r₁).obj x)).IsLE ((2 * e + 2 * 0 : ℕ) : ℤ) := fun x ↦ by
    haveI : ((lerayShriekAb i₃ r₃).obj ((G ⋙ Sp (SmallEtaleAbelianSheaf X) 0).obj x)).IsLE ((2 * e + 2 * 0 : ℕ) : ℤ) :=
      inferInstanceAs (((lerayShriekAb i₃ r₃).obj ((G ⋙ Sp (SmallEtaleAbelianSheaf X) 0).obj x)).IsLE ((2 * e : ℕ) : ℤ))
    exact DerivedCategory.Plus.TStructure.t.isLE_of_iso ((lerayProjectiveCompositionNatIso (k ≫ q ≫ w) i₃ r₃ i₂ r₂ i₁ r₁ hr₃ hr₂ hr₁ h₄ (G ⋙ Sp (SmallEtaleAbelianSheaf X) 0) hG).app x) _
  haveI iRa : ∀ x, ((((G ⋙ Sp (SmallEtaleAbelianSheaf X) 0) ⋙ lerayShriekAb i₁ r₁) ⋙ lerayShriekAb i₂ r₂).obj x).IsLE ((2 * e : ℕ) : ℤ) := fun x ↦ iR x
  haveI iRb : ∀ x, ((((G ⋙ Sp (SmallEtaleAbelianSheaf X) 0) ⋙ lerayShriekAb i₁ r₁) ⋙ lerayShriekAb i₂ r₂).obj x).IsLE ((2 * e + 2 * 0 : ℕ) : ℤ) := fun x ↦ iR x
  haveI iRak : ∀ x, (((((G ⋙ Sp (SmallEtaleAbelianSheaf X) 0) ⋙ lerayShriekAb i₁ r₁) ⋙ lerayShriekAb i₂ r₂) ⋙ pullPlus (shriek k)).obj x).IsLE ((2 * e : ℕ) : ℤ) :=
    fun x ↦ shriek_isLE k _ _
  haveI iRbk : ∀ x, (((((G ⋙ Sp (SmallEtaleAbelianSheaf X) 0) ⋙ lerayShriekAb i₁ r₁) ⋙ lerayShriekAb i₂ r₂) ⋙ pullPlus (shriek k)).obj x).IsLE
      ((2 * e + 2 * 0 : ℕ) : ℤ) := fun x ↦ shriek_isLE k _ _
  have base : ∀ x, ((lerayShriekAb i₂ r₂).obj ((Sp _ 0).obj ((((G ⋙ Sp (SmallEtaleAbelianSheaf X) 0) ⋙ lerayShriekAb i₁ r₁) ⋙ Hp (SmallEtaleAbelianSheaf T) ((2 * e : ℕ) : ℤ)).obj x))).IsLE 0 := fun x ↦ by
    haveI : ((lerayShriekAb i₂ r₂).obj ((Sp _ 0).obj ((RfShriek.higher i₁ r₁ (2 * e)).obj (G.obj x)))).IsLE 0 :=
      inferInstanceAs (((lerayShriekAb i₂ r₂).obj (((G ⋙ RfShriek.higher i₁ r₁ (2 * e)) ⋙ Sp _ 0).obj x)).IsLE ((2 * 0 : ℕ) : ℤ))
    exact DerivedCategory.Plus.TStructure.t.isLE_of_iso ((lerayShriekAb i₂ r₂).mapIso
      ((Sp _ 0).mapIso ((shriekHigherNatIso i₁ r₁ (2 * e)).app (G.obj x)))).symm _
  haveI iK : ∀ x, (((((G ⋙ Sp (SmallEtaleAbelianSheaf X) 0) ⋙ lerayShriekAb i₁ r₁) ⋙ Hp (SmallEtaleAbelianSheaf T) ((2 * e : ℕ) : ℤ)) ⋙ Sp (SmallEtaleAbelianSheaf T) ((0 : ℕ) : ℤ)).obj x).IsLE ((0 : ℕ) : ℤ) := fun x ↦
    inferInstanceAs (((Sp (SmallEtaleAbelianSheaf T) ((0 : ℕ) : ℤ)).obj ((((G ⋙ Sp (SmallEtaleAbelianSheaf X) 0) ⋙ lerayShriekAb i₁ r₁) ⋙ Hp (SmallEtaleAbelianSheaf T) ((2 * e : ℕ) : ℤ)).obj x)).IsLE _)
  haveI iKi : ∀ x, ((((((G ⋙ Sp (SmallEtaleAbelianSheaf X) 0) ⋙ lerayShriekAb i₁ r₁) ⋙ Hp (SmallEtaleAbelianSheaf T) ((2 * e : ℕ) : ℤ)) ⋙ Sp (SmallEtaleAbelianSheaf T) ((0 : ℕ) : ℤ)) ⋙ pullPlus (shriek i₂)).obj x).IsLE ((0 : ℕ) : ℤ) := fun x ↦ shriek_isLE i₂ _ _
  haveI iKR : ∀ x, ((lerayShriekAb i₂ r₂).obj (((((G ⋙ Sp (SmallEtaleAbelianSheaf X) 0) ⋙ lerayShriekAb i₁ r₁) ⋙ Hp (SmallEtaleAbelianSheaf T) ((2 * e : ℕ) : ℤ)) ⋙ Sp (SmallEtaleAbelianSheaf T) ((0 : ℕ) : ℤ)).obj x)).IsLE ((2 * 0 : ℕ) : ℤ) := fun x ↦ base x
  haveI iKn : ∀ x, (((((G ⋙ Sp (SmallEtaleAbelianSheaf X) 0) ⋙ lerayShriekAb i₁ r₁) ⋙ Hp (SmallEtaleAbelianSheaf T) ((2 * e : ℕ) : ℤ)) ⋙ Sp (SmallEtaleAbelianSheaf T) ((2 * e : ℕ) : ℤ)).obj x).IsLE ((2 * e : ℕ) : ℤ) := fun x ↦
    inferInstanceAs (((Sp (SmallEtaleAbelianSheaf T) ((2 * e : ℕ) : ℤ)).obj ((((G ⋙ Sp (SmallEtaleAbelianSheaf X) 0) ⋙ lerayShriekAb i₁ r₁) ⋙ Hp (SmallEtaleAbelianSheaf T) ((2 * e : ℕ) : ℤ)).obj x)).IsLE _)
  haveI iKni : ∀ x, ((((((G ⋙ Sp (SmallEtaleAbelianSheaf X) 0) ⋙ lerayShriekAb i₁ r₁) ⋙ Hp (SmallEtaleAbelianSheaf T) ((2 * e : ℕ) : ℤ)) ⋙ Sp (SmallEtaleAbelianSheaf T) ((2 * e : ℕ) : ℤ)) ⋙ pullPlus (shriek i₂)).obj x).IsLE ((2 * e : ℕ) : ℤ) := fun x ↦
    shriek_isLE i₂ _ _
  have hL := lerayLevelDiagram_comp_shriek i₁ r₁ (G ⋙ Sp (SmallEtaleAbelianSheaf X) 0) hG
  have hGa : ∀ a : ℤ, LerayLevelDiagram ((((G ⋙ Sp (SmallEtaleAbelianSheaf X) 0) ⋙ lerayShriekAb i₁ r₁) ⋙ Hp (SmallEtaleAbelianSheaf T) ((2 * e : ℕ) : ℤ)) ⋙ Sp (SmallEtaleAbelianSheaf T) a) := fun a ↦
    lerayLevelDiagram_comp_homology_single_deg ((G ⋙ Sp (SmallEtaleAbelianSheaf X) 0) ⋙ lerayShriekAb i₁ r₁) hL ((2 * e : ℕ) : ℤ) a
  have t₂ : ∀ (x : D) (a : ℤ), ∃ N : ℕ, (ℓ ^ N) • 𝟙 ((Hp _ a).obj ((lerayShriekAb i₂ r₂).obj (((G ⋙ Sp (SmallEtaleAbelianSheaf X) 0) ⋙ lerayShriekAb i₁ r₁).obj x))) = 0 :=
    fun x a ↦ by
      obtain ⟨N, hN⟩ := ht₃ x a
      exact ⟨N, tors_iso ((Hp _ a).mapIso ((lerayProjectiveCompositionNatIso (k ≫ q ≫ w) i₃ r₃ i₂ r₂ i₁ r₁ hr₃ hr₂ hr₁ h₄ (G ⋙ Sp (SmallEtaleAbelianSheaf X) 0) hG).app x)).symm hN⟩
  have t₃ : ∀ (x : D) (a : ℤ), ∃ N : ℕ, (ℓ ^ N) • 𝟙 ((Hp _ a).obj (((((G ⋙ Sp (SmallEtaleAbelianSheaf X) 0) ⋙ lerayShriekAb i₁ r₁) ⋙ Hp (SmallEtaleAbelianSheaf T) ((2 * e : ℕ) : ℤ)) ⋙ Sp (SmallEtaleAbelianSheaf T) ((2 * e : ℕ) : ℤ)).obj x)) = 0 := fun x a ↦ by
    obtain ⟨N, hN⟩ := ht₁ x ((2 * e : ℕ) : ℤ)
    exact ⟨N, tors_map (Sp (SmallEtaleAbelianSheaf T) ((2 * e : ℕ) : ℤ) ⋙ Hp _ a) hN⟩
  have t₆ : ∀ (x : D) (a : ℤ), ∃ N : ℕ, (ℓ ^ N) • 𝟙 ((Hp _ a).obj ((lerayShriekAb i₂ r₂).obj (((((G ⋙ Sp (SmallEtaleAbelianSheaf X) 0) ⋙ lerayShriekAb i₁ r₁) ⋙ Hp (SmallEtaleAbelianSheaf T) ((2 * e : ℕ) : ℤ)) ⋙ Sp (SmallEtaleAbelianSheaf T) ((0 : ℕ) : ℤ)).obj x))) = 0 :=
    fun x a ↦ by
      obtain ⟨N, hN⟩ := ht₂ x a
      exact ⟨N, tors_iso ((Hp _ a).mapIso ((lerayShriekAb i₂ r₂).mapIso
        ((Sp _ 0).mapIso ((shriekHigherNatIso i₁ r₁ (2 * e)).app (G.obj x))))) hN⟩
  have t₄ : ∀ (x : D) (a : ℤ), ∃ N : ℕ, (ℓ ^ N) • 𝟙 ((Hp _ a).obj ((lerayShriekAb i₂ r₂).obj (((((G ⋙ Sp (SmallEtaleAbelianSheaf X) 0) ⋙ lerayShriekAb i₁ r₁) ⋙ Hp (SmallEtaleAbelianSheaf T) ((2 * e : ℕ) : ℤ)) ⋙ Sp (SmallEtaleAbelianSheaf T) ((2 * e : ℕ) : ℤ)).obj x))) = 0 :=
    fun x a ↦ lerayShriekAb_single_torsion i₂ r₂ ((((G ⋙ Sp (SmallEtaleAbelianSheaf X) 0) ⋙ lerayShriekAb i₁ r₁) ⋙ Hp (SmallEtaleAbelianSheaf T) ((2 * e : ℕ) : ℤ)).obj x) ℓ (t₆ x) (2 * e) a
  have t₅ : ∀ (x : D) (a : ℤ), ∃ N : ℕ, (ℓ ^ N) • 𝟙 ((Hp _ a).obj (((((G ⋙ Sp (SmallEtaleAbelianSheaf X) 0) ⋙ lerayShriekAb i₁ r₁) ⋙ Hp (SmallEtaleAbelianSheaf T) ((2 * e : ℕ) : ℤ)) ⋙ Sp (SmallEtaleAbelianSheaf T) ((0 : ℕ) : ℤ)).obj x)) = 0 := fun x a ↦ by
    obtain ⟨N, hN⟩ := ht₁ x ((2 * e : ℕ) : ℤ)
    exact ⟨N, tors_map (Sp (SmallEtaleAbelianSheaf T) ((0 : ℕ) : ℤ) ⋙ Hp _ a) hN⟩
  refine s1_core (shriek k ⋙ Sp _ 0 ⋙ derivedPush q ⋙ Hp (SmallEtaleAbelianSheaf S) (2 * (d : ℤ)))
    (derivedShriekHigher k q ((2 * d : ℕ) : ℤ)) (kRead k q (2 * (d : ℤ)) ((2 * d : ℕ) : ℤ) (by push_cast; ring))
    _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    ((Hp (SmallEtaleAbelianSheaf S) (((2 * e : ℕ) : ℤ) + 2 * (d : ℤ))).map
      ((lerayProjectiveCompositionNatIso w j p k₁ q₁ i₁ r₁ hp hq₁ hr₁ h₁ (G ⋙ Sp (SmallEtaleAbelianSheaf X) 0) hG).hom.app x))
    _ _ _ _ _ _
    ((Hp (SmallEtaleAbelianSheaf S) (((2 * e + 2 * 0 : ℕ) : ℤ) + 2 * (d : ℤ))).map
      ((lerayProjectiveCompositionNatIso w k₁ q₁ k q i₂ r₂ hq₁ hq hr₂ h₂ ((G ⋙ Sp (SmallEtaleAbelianSheaf X) 0) ⋙ lerayShriekAb i₁ r₁) hL).hom.app x))
    ((lerayShriekTopReadNatIso k q hq d ℓ hd hS (((G ⋙ Sp (SmallEtaleAbelianSheaf X) 0) ⋙ lerayShriekAb i₁ r₁) ⋙ lerayShriekAb i₂ r₂) (2 * e + 2 * 0) t₂).hom.app x)
    _ _
    ((Hp (SmallEtaleAbelianSheaf S) (((2 * e : ℕ) : ℤ) + 2 * (d : ℤ))).map
      ((lerayProjectiveCompositionNatIso w j p k q i₃ r₃ hp hq hr₃ h₃ (G ⋙ Sp (SmallEtaleAbelianSheaf X) 0) hG).hom.app x))
    ((lerayShriekTopReadNatIso k q hq d ℓ hd hS ((G ⋙ Sp (SmallEtaleAbelianSheaf X) 0) ⋙ lerayShriekAb i₃ r₃) (2 * e) ht₃).hom.app x)
    ((Hp (SmallEtaleAbelianSheaf S) (((2 * e : ℕ) : ℤ) + 2 * (d : ℤ))).map ((lerayShriekAb k q).map
      ((lerayProjectiveCompositionNatIso (k ≫ q ≫ w) i₃ r₃ i₂ r₂ i₁ r₁ hr₃ hr₂ hr₁ h₄ (G ⋙ Sp (SmallEtaleAbelianSheaf X) 0) hG).hom.app x)))
    ((Hp (SmallEtaleAbelianSheaf E) ((2 * e : ℕ) : ℤ)).map ((lerayProjectiveCompositionNatIso (k ≫ q ≫ w) i₃ r₃ i₂ r₂ i₁ r₁ hr₃ hr₂ hr₁ h₄ (G ⋙ Sp (SmallEtaleAbelianSheaf X) 0) hG).hom.app x))
    ((Hp (SmallEtaleAbelianSheaf E) (((2 * e : ℕ) : ℤ) + 2 * ((0 : ℕ) : ℤ))).map ((lerayProjectiveCompositionNatIso (k ≫ q ≫ w) i₃ r₃ i₂ r₂ i₁ r₁ hr₃ hr₂ hr₁ h₄ (G ⋙ Sp (SmallEtaleAbelianSheaf X) 0) hG).hom.app x))
    ?h1 ?h2
    (lerayShriekCorner_firstTop_twoStep w k₁ q₁ k q i₂ r₂ i₁ r₁ hq₁ hq hr₂ h₂ d e ℓ hd₁ hd he₂ hS hE G hL hGa
      base ht₁ t₂ t₃ t₄ t₅ t₆ x)
    ?h4 ?h6 ?h7 ?h8 ?h7' ?h5n
    (lerayShriekCorner_firstTop_unit i₁ r₁ i₂ r₂ hr₂ e ℓ he₂ hE G t₅ x) ?hβ3 ?hβ2
  case h1 => as_aux_lemma =>
    exact lerayProjectiveEdgeNatIso_app w j p k₁ q₁ i₁ r₁ hp hq₁ hr₁ h₁ d (2 * e) ℓ hd₁ hS (G ⋙ Sp (SmallEtaleAbelianSheaf X) 0) hG ht₁ x
  case h4 => as_aux_lemma =>
    exact lerayProjectiveEdgeNatIso_app w k₁ q₁ k q i₂ r₂ hq₁ hq hr₂ h₂ d (2 * e + 2 * 0) ℓ hd hS ((G ⋙ Sp (SmallEtaleAbelianSheaf X) 0) ⋙ lerayShriekAb i₁ r₁) hL t₂ x
  case h7 => as_aux_lemma =>
    exact lerayProjectiveEdgeNatIso_app w j p k q i₃ r₃ hp hq hr₃ h₃ d (2 * e) ℓ hd hS (G ⋙ Sp (SmallEtaleAbelianSheaf X) 0) hG ht₃ x
  case h8 => as_aux_lemma =>
    exact lerayProjectiveEdgeNatIso_app (k ≫ q ≫ w) i₃ r₃ i₂ r₂ i₁ r₁ hr₃ hr₂ hr₁ h₄ 0 (2 * e) ℓ he₂ hE (G ⋙ Sp (SmallEtaleAbelianSheaf X) 0) hG
      ht₁ x
  case h7' => as_aux_lemma =>
    exact rs_h7 _ _ (by push_cast; ring) _ _ (eqToHom_trans _ _) _ rfl
  case hβ3 => as_aux_lemma => exact (kRead_app k q _ _ _ _).symm
  case hβ2 => as_aux_lemma => exact (kRead_app k q _ _ _ _).symm
  case h5n => as_aux_lemma =>
    have hc := lerayShriekTopReadNatIso_crossNatural k q hq d ℓ hd hS ((G ⋙ Sp (SmallEtaleAbelianSheaf X) 0) ⋙ lerayShriekAb i₃ r₃)
      (((G ⋙ Sp (SmallEtaleAbelianSheaf X) 0) ⋙ lerayShriekAb i₁ r₁) ⋙ lerayShriekAb i₂ r₂) (2 * e) ht₃ t₂ x x ((lerayProjectiveCompositionNatIso (k ≫ q ≫ w) i₃ r₃ i₂ r₂ i₁ r₁ hr₃ hr₂ hr₁ h₄ (G ⋙ Sp (SmallEtaleAbelianSheaf X) 0) hG).hom.app x)
    have hTw : lerayShriekTopReadNatIso k q hq d ℓ hd hS (((G ⋙ Sp (SmallEtaleAbelianSheaf X) 0) ⋙ lerayShriekAb i₁ r₁) ⋙ lerayShriekAb i₂ r₂) (2 * e) t₂ =
        lerayShriekTopReadNatIso k q hq d ℓ hd hS (((G ⋙ Sp (SmallEtaleAbelianSheaf X) 0) ⋙ lerayShriekAb i₁ r₁) ⋙ lerayShriekAb i₂ r₂) (2 * e + 2 * 0) t₂ := rfl
    rw [hTw] at hc
    exact hc
  case h6 => as_aux_lemma =>
    exact h6_full (G ⋙ Sp (SmallEtaleAbelianSheaf X) 0) (lerayShriekAb i₁ r₁) (lerayShriekAb k₁ q₁) (lerayShriekAb j p)
      (lerayShriekAb i₂ r₂) (lerayShriekAb k q) (lerayShriekAb i₃ r₃) _ _ _ _
      (lerayProjectiveCompositionNatIso_cocycle w j p k₁ q₁ k q i₁ r₁ i₂ r₂ i₃ r₃ hp hq₁ hq hr₁ hr₂ hr₃ h₁ h₂ h₃ h₄
        (G ⋙ Sp (SmallEtaleAbelianSheaf X) 0) hG)
      (Hp (SmallEtaleAbelianSheaf S) (((2 * e : ℕ) : ℤ) + 2 * (d : ℤ)))
      (Hp (SmallEtaleAbelianSheaf S) (((2 * e + 2 * 0 : ℕ) : ℤ) + 2 * (d : ℤ)))
      (congrArg (Hp (SmallEtaleAbelianSheaf S)) (by push_cast; ring))
      (fun t ↦ (Hp (SmallEtaleAbelianSheaf S) ((2 * t : ℕ) : ℤ)).obj ((lerayShriekAb j p).obj ((G ⋙ Sp (SmallEtaleAbelianSheaf X) 0).obj x)))
      (d + e) x _ _ _
  case h2 => as_aux_lemma =>
    have hc := lerayProjectiveEdgeNatIso_crossNat w k₁ q₁ k q i₂ r₂ hq₁ hq hr₂ h₂ d (2 * 0) ℓ hd hS ((((G ⋙ Sp (SmallEtaleAbelianSheaf X) 0) ⋙ lerayShriekAb i₁ r₁) ⋙ Hp (SmallEtaleAbelianSheaf T) ((2 * e : ℕ) : ℤ)) ⋙ Sp (SmallEtaleAbelianSheaf T) ((0 : ℕ) : ℤ)) (hGa _)
      ((G ⋙ RfShriek.higher i₁ r₁ (2 * e)) ⋙ Sp (SmallEtaleAbelianSheaf T) 0) hG' t₆ ht₂ (x₁ := x) (x₂ := x)
      ((Sp (SmallEtaleAbelianSheaf T) 0).map ((shriekHigherNatIso i₁ r₁ (2 * e)).hom.app (G.obj x)))
    exact chain2 (hp_shift (m := ((2 * d : ℕ) : ℤ)) (n := ((2 * 0 : ℕ) : ℤ) + 2 * (d : ℤ))
      (by push_cast; ring) ((lerayShriekAb k₁ q₁).map ((Sp (SmallEtaleAbelianSheaf T) 0).map
        ((shriekHigherNatIso i₁ r₁ (2 * e)).hom.app (G.obj x))))) hc

end WeilConjectures.Etale
end

end
