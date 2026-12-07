-- Prove2me | solution 1 for WeilConjectures.Etale.lerayShriekTopRead_finite_zero_app_of_objIso
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-04T07:38:59.039406+00:00
-- url     : https://prove2.me/submissions/48f2bb7d-00be-4c00-8403-3746dbe5317f

import Mathlib
import Definitions.hex_4f.hex_53.Def_WeilConjectures_Etale_LerayShriekTopReadFiniteZeroAppOfObjIsoDefs
import Definitions.hex_db.hex_42.Def_WeilConjectures_Etale_RfShriekObjIso
import Definitions.hex_3f.hex_b6.Def_WeilConjectures_Etale_CrsF2Heavy
import Theorems.hex_37.hex_cb.Thm_WeilConjectures_Etale_lerayShriekTopReadNatIso_crossNatural
import Theorems.hex_75.hex_1d.Thm_WeilConjectures_Etale_lerayShriekTopReadNatIso_single
import Theorems.hex_49.hex_08.Thm_WeilConjectures_Etale_shriekHigherNatIso_zero_read

attribute [local instance] WeilConjectures.Etale.c13rsShriekLimits

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.lerayShriekTopRead_finite_zero_app_of_objIso`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false
noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale
open WeilConjectures.TraceFormula.Additivity (LocallyProjective)
open WeilConjectures.TraceFormula.Additivity (pullPlus)
open WeilConjectures.TraceFormula.Proj (derivedPush)
open WeilConjectures.PoincareDuality.TraceFK (lerayShriekAb lerayShriekTopReadNatIso exactPlusSingleNatIso shriekHigherNatIso derivedShriekHigher)

local notation "Hp" => DerivedCategory.Plus.homologyFunctor
local notation "Sp" => DerivedCategory.Plus.singleFunctor

open private WeilConjectures.PoincareDuality.TraceFK.singleHomology from Definitions.hex_5d.hex_d7.Def_WeilConjectures_PoincareDuality_TraceFKTopEdgeReadbackNat

local notation "sH" => WeilConjectures.PoincareDuality.TraceFK.singleHomology

namespace WeilConjectures.Etale

attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale

set_option maxHeartbeats 700000 in
set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in

private theorem lerayShriekTopRead_finite_zero_app_old {K : Type} [Field K] [PerfectField K] {X M Y S Q : Scheme.{0}}
    (i : X ⟶ M) [IsOpenImmersion i] (r : M ⟶ Y) [IsFinite r] (k : Y ⟶ Q) [IsOpenImmersion k] (q : Q ⟶ S) [IsProper q]
    [IsLocallyNoetherian S] (hq : LocallyProjective K q) (ℓ : ℕ)
    (hd : ∀ s : S, topologicalKrullDim ↥((k ≫ q).base ⁻¹' {s}) ≤ (0 : ℕ)) (hS : IsUnit (ℓ : Γ(S, ⊤)))
    {D : Type*} [Category* D] (G : D ⥤ SmallEtaleAbelianSheaf X)
    [∀ x, (((G ⋙ Sp _ 0) ⋙ lerayShriekAb i r).obj x).IsLE ((2 * 0 : ℕ) : ℤ)]
    (ht : ∀ (x : D) (a : ℤ), ∃ N : ℕ, (ℓ ^ N) • 𝟙 ((Hp _ a).obj
      ((lerayShriekAb i r).obj ((G ⋙ Sp _ 0).obj x))) = 0) (x : D) {Z : SmallEtaleAbelianSheaf S}
    (u : (derivedShriekHigher k q ((2 * 0 : ℕ) : ℤ)).obj ((RfShriek.higher i r (2 * 0)).obj (G.obj x)) ⟶ Z) :
    (lerayShriekTopReadNatIso k q hq 0 ℓ hd hS ((G ⋙ Sp (SmallEtaleAbelianSheaf X) 0) ⋙ lerayShriekAb i r)
        (2 * 0) ht).hom.app x ≫
      (derivedPush q ⋙ Hp (SmallEtaleAbelianSheaf S) (2 * ((0 : ℕ) : ℤ))).map
        ((exactPlusSingleNatIso (shriek k) 0).inv.app ((Hp (SmallEtaleAbelianSheaf Y) ((2 * 0 : ℕ) : ℤ)).obj
          ((lerayShriekAb i r).obj ((G ⋙ Sp (SmallEtaleAbelianSheaf X) 0).obj x)))) ≫
      (derivedShriekHigher k q ((2 * 0 : ℕ) : ℤ)).map ((shriekHigherNatIso i r (2 * 0)).hom.app (G.obj x)) ≫ u =
    (Hp (SmallEtaleAbelianSheaf S) (((2 * 0 : ℕ) : ℤ) + 2 * ((0 : ℕ) : ℤ))).map ((lerayShriekAb k q).map (crsFI i r G x).hom) ≫
      (Hp (SmallEtaleAbelianSheaf S) (((0 : ℕ) : ℤ) + 2 * ((0 : ℕ) : ℤ))).map ((derivedPush q).map
        ((exactPlusSingleNatIso (shriek k) ((0 : ℕ) : ℤ)).hom.app ((G ⋙ (shriek i ⋙ smallEtalePushforward r)).obj x) ≫
          (Sp (SmallEtaleAbelianSheaf Q) ((0 : ℕ) : ℤ)).map ((shriek k).map
            ((sH ((0 : ℕ) : ℤ) : _ ≅ 𝟭 (SmallEtaleAbelianSheaf Y)).inv.app ((G ⋙ (shriek i ⋙ smallEtalePushforward r)).obj x))))) ≫
      (derivedPush q ⋙ Hp (SmallEtaleAbelianSheaf S) (2 * ((0 : ℕ) : ℤ))).map
        ((exactPlusSingleNatIso (shriek k) 0).inv.app ((Hp (SmallEtaleAbelianSheaf Y) ((2 * 0 : ℕ) : ℤ)).obj
          ((crsF₂ i r G).obj x))) ≫
      (derivedShriekHigher k q ((2 * 0 : ℕ) : ℤ)).map
        ((sH ((0 : ℕ) : ℤ) : _ ≅ 𝟭 (SmallEtaleAbelianSheaf Y)).hom.app
          ((smallEtalePushforward r).obj ((shriek i).obj (G.obj x)))) ≫
      (derivedShriekHigher k q ((2 * 0 : ℕ) : ℤ)).map
        ((higherDirectImageZeroIso r).inv.app ((shriek i).obj (G.obj x))) ≫ u := by

  haveI i1 : ∀ x, ((crsF₂ i r G).obj x).IsLE ((2 * 0 : ℕ) : ℤ) := fun x =>
    inferInstanceAs (((Sp (SmallEtaleAbelianSheaf Y) ((0 : ℕ) : ℤ)).obj ((smallEtalePushforward r).obj ((shriek i).obj (G.obj x)))).IsLE ((0 : ℕ) : ℤ))
  haveI i2 : ∀ x, (((crsF₂ i r G) ⋙ pullPlus (shriek k)).obj x).IsLE ((2 * 0 : ℕ) : ℤ) := fun x => by
    haveI : ((shriek k ⋙ Sp (SmallEtaleAbelianSheaf Q) ((0 : ℕ) : ℤ)).obj ((smallEtalePushforward r).obj ((shriek i).obj (G.obj x)))).IsLE
        ((2 * 0 : ℕ) : ℤ) :=
      inferInstanceAs (((Sp (SmallEtaleAbelianSheaf Q) ((0 : ℕ) : ℤ)).obj
        ((shriek k).obj ((smallEtalePushforward r).obj ((shriek i).obj (G.obj x))))).IsLE ((0 : ℕ) : ℤ))
    exact DerivedCategory.Plus.TStructure.t.isLE_of_iso
      ((exactPlusSingleNatIso (shriek k) ((0 : ℕ) : ℤ)).app ((smallEtalePushforward r).obj ((shriek i).obj (G.obj x)))).symm _
  haveI i0 : ∀ x, ((((G ⋙ Sp (SmallEtaleAbelianSheaf X) 0) ⋙ lerayShriekAb i r)).obj x).IsLE ((2 * 0 : ℕ) : ℤ) :=
    fun x => inferInstance
  haveI i3 : ∀ x, ((((G ⋙ Sp (SmallEtaleAbelianSheaf X) 0) ⋙ lerayShriekAb i r) ⋙ pullPlus (shriek k)).obj x).IsLE ((2 * 0 : ℕ) : ℤ) := fun x => by
    haveI : ((pullPlus (shriek k)).obj ((crsF₂ i r G).obj x)).IsLE ((2 * 0 : ℕ) : ℤ) := i2 x
    exact DerivedCategory.Plus.TStructure.t.isLE_of_iso ((pullPlus (shriek k)).mapIso (crsFI i r G x)).symm _
  have h₂ : ∀ (x : D) (a : ℤ), ∃ N : ℕ, (ℓ ^ N) • 𝟙 ((Hp _ a).obj ((crsF₂ i r G).obj x)) = 0 := by
    intro x a
    obtain ⟨N, hN⟩ := ht x a
    refine ⟨N, ?_⟩
    let e := (Hp (SmallEtaleAbelianSheaf Y) a).mapIso (crsFI i r G x)
    have : (ℓ ^ N) • 𝟙 ((Hp _ a).obj ((crsF₂ i r G).obj x)) = e.inv ≫ ((ℓ ^ N) • 𝟙 ((Hp _ a).obj (((G ⋙ Sp (SmallEtaleAbelianSheaf X) 0) ⋙ lerayShriekAb i r).obj x))) ≫ e.hom := by
      simp only [Preadditive.comp_nsmul, Preadditive.nsmul_comp, Category.id_comp, Iso.inv_hom_id]
    rw [this]
    erw [hN]
    simp
  have N := lerayShriekTopReadNatIso_crossNatural k q hq 0 ℓ hd hS ((G ⋙ Sp (SmallEtaleAbelianSheaf X) 0) ⋙ lerayShriekAb i r) (crsF₂ i r G) (2 * 0) ht h₂ x x (crsFI i r G x).hom
  have hz : (shriekHigherNatIso i r (2 * 0)).hom.app (G.obj x) =
      (Hp (SmallEtaleAbelianSheaf Y) ((0 : ℕ) : ℤ)).map (crsFI i r G x).hom ≫
        (sH ((0 : ℕ) : ℤ) : _ ≅ 𝟭 (SmallEtaleAbelianSheaf Y)).hom.app
          ((smallEtalePushforward r).obj ((shriek i).obj (G.obj x))) ≫
        (higherDirectImageZeroIso r).inv.app ((shriek i).obj (G.obj x)) := by
    have z := shriekHigherNatIso_zero_read i r (G.obj x) (𝟙 _)
    simp only [Category.comp_id, CategoryTheory.Functor.map_id] at z
    erw [Category.comp_id] at z
    refine (cancel_mono ((higherDirectImageZeroIso r).hom.app ((shriek i).obj (G.obj x)))).1 ?_
    rw [Category.assoc, Category.assoc, Iso.inv_hom_id_app]
    erw [Category.comp_id]
    exact z
  rw [hz, Functor.map_comp, Functor.map_comp]
  simp only [Category.assoc]
  have hε := congrArg (derivedPush q ⋙ Hp (SmallEtaleAbelianSheaf S) (2 * ((0 : ℕ) : ℤ))).map
    ((exactPlusSingleNatIso (shriek k) 0).inv.naturality ((Hp (SmallEtaleAbelianSheaf Y) ((2 * 0 : ℕ) : ℤ)).map (crsFI i r G x).hom))
  have hε' : (derivedPush q ⋙ Hp (SmallEtaleAbelianSheaf S) (2 * ((0 : ℕ) : ℤ))).map
        ((exactPlusSingleNatIso (shriek k) 0).inv.app ((Hp (SmallEtaleAbelianSheaf Y) ((2 * 0 : ℕ) : ℤ)).obj
          ((lerayShriekAb i r).obj ((G ⋙ Sp (SmallEtaleAbelianSheaf X) 0).obj x)))) ≫
      (derivedShriekHigher k q ((2 * 0 : ℕ) : ℤ)).map ((Hp (SmallEtaleAbelianSheaf Y) ((0 : ℕ) : ℤ)).map (crsFI i r G x).hom) =
      (derivedPush q ⋙ Hp (SmallEtaleAbelianSheaf S) (2 * ((0 : ℕ) : ℤ))).map
        ((shriek k ⋙ Sp (SmallEtaleAbelianSheaf Q) 0).map ((Hp (SmallEtaleAbelianSheaf Y) ((2 * 0 : ℕ) : ℤ)).map (crsFI i r G x).hom)) ≫
      (derivedPush q ⋙ Hp (SmallEtaleAbelianSheaf S) (2 * ((0 : ℕ) : ℤ))).map
        ((exactPlusSingleNatIso (shriek k) 0).inv.app ((Hp (SmallEtaleAbelianSheaf Y) ((2 * 0 : ℕ) : ℤ)).obj ((crsF₂ i r G).obj x))) := by
    simp only [Functor.map_comp] at hε
    exact hε.symm
  have hε'' := fun {Z : SmallEtaleAbelianSheaf S} (u : _ ⟶ Z) =>
    (Category.assoc _ _ u).symm.trans ((congrArg (· ≫ u) hε').trans (Category.assoc _ _ u))
  rw [hε'']
  have N' : (lerayShriekTopReadNatIso k q hq 0 ℓ hd hS ((G ⋙ Sp (SmallEtaleAbelianSheaf X) 0) ⋙ lerayShriekAb i r)
        (2 * 0) ht).hom.app x ≫
      (derivedPush q ⋙ Hp (SmallEtaleAbelianSheaf S) (2 * ((0 : ℕ) : ℤ))).map
        ((shriek k ⋙ Sp (SmallEtaleAbelianSheaf Q) 0).map ((Hp (SmallEtaleAbelianSheaf Y) ((2 * 0 : ℕ) : ℤ)).map (crsFI i r G x).hom)) =
      (Hp (SmallEtaleAbelianSheaf S) (((2 * 0 : ℕ) : ℤ) + 2 * ((0 : ℕ) : ℤ))).map ((lerayShriekAb k q).map (crsFI i r G x).hom) ≫
        (lerayShriekTopReadNatIso k q hq 0 ℓ hd hS (crsF₂ i r G) (2 * 0) h₂).hom.app x := N
  have N'' := fun {Z : SmallEtaleAbelianSheaf S} (u : _ ⟶ Z) =>
    (Category.assoc _ _ u).symm.trans ((congrArg (· ≫ u) N').trans (Category.assoc _ _ u))
  rw [N'']
  haveI j1 : ∀ x, (((G ⋙ (shriek i ⋙ smallEtalePushforward r)) ⋙ Sp (SmallEtaleAbelianSheaf Y) ((0 : ℕ) : ℤ)).obj x).IsLE ((0 : ℕ) : ℤ) := i1
  haveI j2 : ∀ x, ((((G ⋙ (shriek i ⋙ smallEtalePushforward r)) ⋙ Sp (SmallEtaleAbelianSheaf Y) ((0 : ℕ) : ℤ)) ⋙ pullPlus (shriek k)).obj x).IsLE
      ((0 : ℕ) : ℤ) := i2
  have TS := lerayShriekTopReadNatIso_single k q hq 0 ℓ hd hS (G ⋙ (shriek i ⋙ smallEtalePushforward r)) h₂ x
  have e2 : (lerayShriekTopReadNatIso k q hq 0 ℓ hd hS (crsF₂ i r G) (2 * 0) h₂).hom.app x =
      (lerayShriekTopReadNatIso k q hq 0 ℓ hd hS ((G ⋙ (shriek i ⋙ smallEtalePushforward r)) ⋙ Sp (SmallEtaleAbelianSheaf Y) ((0 : ℕ) : ℤ))
        0 h₂).hom.app x := rfl
  rw [e2, TS]
  erw [eqToHom_refl, Category.comp_id]

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in

theorem _root_.solution {K : Type} [Field K] [PerfectField K] {X M Y S Q : Scheme.{0}}
    (i : X ⟶ M) [IsOpenImmersion i] (r : M ⟶ Y) [IsFinite r] (k : Y ⟶ Q) [IsOpenImmersion k] (q : Q ⟶ S) [IsProper q]
    [IsLocallyNoetherian S] (hq : LocallyProjective K q) (ℓ : ℕ)
    (hd : ∀ s : S, topologicalKrullDim ↥((k ≫ q).base ⁻¹' {s}) ≤ (0 : ℕ)) (hS : IsUnit (ℓ : Γ(S, ⊤)))
    {D : Type*} [Category* D] (G : D ⥤ SmallEtaleAbelianSheaf X)
    [∀ x, (((G ⋙ Sp _ 0) ⋙ lerayShriekAb i r).obj x).IsLE ((2 * 0 : ℕ) : ℤ)]
    (ht : ∀ (x : D) (a : ℤ), ∃ N : ℕ, (ℓ ^ N) • 𝟙 ((Hp _ a).obj
      ((lerayShriekAb i r).obj ((G ⋙ Sp _ 0).obj x))) = 0) (x : D) {Z : SmallEtaleAbelianSheaf S}
    (u : (derivedShriekHigher k q ((2 * 0 : ℕ) : ℤ)).obj ((RfShriek.higher i r (2 * 0)).obj (G.obj x)) ⟶ Z) :
    (lerayShriekTopReadNatIso k q hq 0 ℓ hd hS ((G ⋙ Sp (SmallEtaleAbelianSheaf X) 0) ⋙ lerayShriekAb i r)
        (2 * 0) ht).hom.app x ≫
      (derivedPush q ⋙ Hp (SmallEtaleAbelianSheaf S) (2 * ((0 : ℕ) : ℤ))).map
        ((exactPlusSingleNatIso (shriek k) 0).inv.app ((Hp (SmallEtaleAbelianSheaf Y) ((2 * 0 : ℕ) : ℤ)).obj
          ((lerayShriekAb i r).obj ((G ⋙ Sp (SmallEtaleAbelianSheaf X) 0).obj x)))) ≫
      (derivedShriekHigher k q ((2 * 0 : ℕ) : ℤ)).map ((shriekHigherNatIso i r (2 * 0)).hom.app (G.obj x)) ≫ u =
    (Hp (SmallEtaleAbelianSheaf S) (((2 * 0 : ℕ) : ℤ) + 2 * ((0 : ℕ) : ℤ))).map ((lerayShriekAb k q).map (crsFI i r G x).hom) ≫
      (Hp (SmallEtaleAbelianSheaf S) (((0 : ℕ) : ℤ) + 2 * ((0 : ℕ) : ℤ))).map ((derivedPush q).map
        ((exactPlusSingleNatIso (shriek k) ((0 : ℕ) : ℤ)).hom.app ((G ⋙ (shriek i ⋙ smallEtalePushforward r)).obj x) ≫
          (Sp (SmallEtaleAbelianSheaf Q) ((0 : ℕ) : ℤ)).map ((shriek k).map
            ((sH ((0 : ℕ) : ℤ) : _ ≅ 𝟭 (SmallEtaleAbelianSheaf Y)).inv.app ((G ⋙ (shriek i ⋙ smallEtalePushforward r)).obj x))))) ≫
      eqToHom (congrArg (fun n => (Hp (SmallEtaleAbelianSheaf S) n).obj _)
        (by simp : ((0 : ℕ) : ℤ) + 2 * ((0 : ℕ) : ℤ) = 2 * ((0 : ℕ) : ℤ))) ≫
      (derivedPush q ⋙ Hp (SmallEtaleAbelianSheaf S) (2 * ((0 : ℕ) : ℤ))).map
        ((exactPlusSingleNatIso (shriek k) 0).inv.app ((Hp (SmallEtaleAbelianSheaf Y) ((2 * 0 : ℕ) : ℤ)).obj
          ((crsF₂ i r G).obj x))) ≫
      (derivedShriekHigher k q ((2 * 0 : ℕ) : ℤ)).map
        ((sH ((0 : ℕ) : ℤ) : _ ≅ 𝟭 (SmallEtaleAbelianSheaf Y)).hom.app
          ((smallEtalePushforward r).obj ((shriek i).obj (G.obj x)))) ≫
      (derivedShriekHigher k q ((2 * 0 : ℕ) : ℤ)).map
        ((higherDirectImageZeroIso r).inv.app ((shriek i).obj (G.obj x))) ≫
      (derivedShriekHigher k q ((2 * 0 : ℕ) : ℤ)).map ((rfShriekObjIso i r (2 * 0) (G.obj x)).inv) ≫
      u := by
  have H := lerayShriekTopRead_finite_zero_app_old i r k q hq ℓ hd hS G ht x u
  erw [eqToHom_refl, Category.id_comp]
  rw [show (rfShriekObjIso i r (2 * 0) (G.obj x)).inv = 𝟙 _ from rfl, CategoryTheory.Functor.map_id,
    Category.id_comp]
  exact H

end WeilConjectures.Etale
end

end
