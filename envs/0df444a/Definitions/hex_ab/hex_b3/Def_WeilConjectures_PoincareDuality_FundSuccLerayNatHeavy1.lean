-- Prove2me | Definitions.hex_ab.hex_b3.Def_WeilConjectures_PoincareDuality_FundSuccLerayNatHeavy1
-- name    : WeilConjectures_PoincareDuality_FundSuccLerayNatHeavy1
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T06:57:25.667803+00:00
-- url     : https://prove2.me/theorems/abb30a5a-a1d0-5390-b5a2-b89a88212f45
-- title:
--   Higher direct images after a finite pushforward
-- statement:
--   For finite $i$: $R^qf_*\circ i_*\cong R^q(f\circ i)_*$, naturally (`pushforwardLerayNat`).
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_4e.hex_34.Def_WeilConjectures_TraceFormula_FinitenessDevissageMidLerayHeavy
import Definitions.hex_7f.hex_9f.Def_WeilConjectures_PoincareDuality_FundSuccLerayNat

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Higher direct images after a finite pushforward -/

noncomputable section

open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits Opposite AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale

namespace WeilConjectures.PoincareDuality.FundSucc.LerayNat

universe u

section Site

variable {C C' : Type (u + 1)} [Category.{u} C] [Category.{u} C']
  {J : GrothendieckTopology C} [HasSheafify J Ab.{u + 1}]
  (J' : GrothendieckTopology C') [HasSheafify J' Ab.{u + 1}]
  (Φ : C' ⥤ C) [Φ.IsContinuous J' J]
  {G G' : Sheaf J Ab.{u + 1}} {α : G ⟶ G'}
  {R : InjectiveResolution G} {R' : InjectiveResolution G'}
  (φ : InjectiveResolution.Hom R R' α) (n : ℕ)



end Site

section Site

variable {C C' : Type (u + 1)} [Category.{u} C] [Category.{u} C']
  {J : GrothendieckTopology C} [HasSheafify J Ab.{u + 1}]
  (J' : GrothendieckTopology C') [HasSheafify J' Ab.{u + 1}]
  (Φ : C' ⥤ C) [Φ.IsContinuous J' J]
  [HasExt.{u + 1} (Sheaf J Ab.{u + 1})]
  {G G' : Sheaf J Ab.{u + 1}} {α : G ⟶ G'}
  {R : InjectiveResolution G} {R' : InjectiveResolution G'}
  (φ : InjectiveResolution.Hom R R' α) (n : ℕ)



end Site

section Site

variable {C C' : Type (u + 1)} [Category.{u} C] [Category.{u} C']
  {J : GrothendieckTopology C} [HasSheafify J Ab.{u + 1}]
  (J' : GrothendieckTopology C') [HasSheafify J' Ab.{u + 1}]
  (Φ : C' ⥤ C) [Φ.IsContinuous J' J]
  [HasExt.{u + 1} (Sheaf J Ab.{u + 1})]
  {G G' : Sheaf J Ab.{u + 1}} {α : G ⟶ G'}
  {R : InjectiveResolution G} {R' : InjectiveResolution G'}
  (φ : InjectiveResolution.Hom R R' α) (n : ℕ)



end Site

section Push

open WeilConjectures.P1Proper WeilConjectures.TraceFormula.Finiteness

variable {D Y X : Scheme.{0}} (i : D ⟶ Y) [IsFinite i] (f : Y ⟶ X)

/-- The pushforward of a map of injective resolutions. -/
def pushResHom {G G' : SmallEtaleAbelianSheaf D} {α : G ⟶ G'} {R : InjectiveResolution G}
    {R' : InjectiveResolution G'} (φ : InjectiveResolution.Hom R R' α) :
    InjectiveResolution.Hom (N18.pushResolution i R) (N18.pushResolution i R')
      ((smallEtalePushforward i).map α) where
  hom := ((smallEtalePushforward i).mapHomologicalComplex _).map φ.hom
  ι_f_zero_comp_hom_f_zero := by
    have h1 := congrArg (fun k ↦ k.f 0)
      ((HomologicalComplex.singleMapHomologicalComplex (smallEtalePushforward i)
        (ComplexShape.up ℕ) 0).inv.naturality α)
    simp only [Functor.comp_map, HomologicalComplex.comp_f,
      Functor.mapHomologicalComplex_map_f] at h1
    change ((HomologicalComplex.singleMapHomologicalComplex (smallEtalePushforward i)
        (ComplexShape.up ℕ) 0).inv.app G).f 0 ≫ (smallEtalePushforward i).map (R.ι.f 0) ≫
        (smallEtalePushforward i).map (φ.hom.f 0) = _ ≫
      (((HomologicalComplex.singleMapHomologicalComplex (smallEtalePushforward i)
        (ComplexShape.up ℕ) 0).inv.app G').f 0 ≫ (smallEtalePushforward i).map (R'.ι.f 0))
    have h2 : (smallEtalePushforward i).map (R.ι.f 0) ≫ (smallEtalePushforward i).map (φ.hom.f 0) =
        (smallEtalePushforward i).map (((CochainComplex.single₀ _).map α).f 0) ≫
          (smallEtalePushforward i).map (R'.ι.f 0) := by
      rw [← Functor.map_comp, φ.ι_f_zero_comp_hom_f_zero, Functor.map_comp]
    erw [h2, reassoc_of% h1]

theorem pushforwardIso_naturality {G G' : SmallEtaleAbelianSheaf D} (α : G ⟶ G') (n : ℕ) :
    (higherDirectImage f (n + 1)).map ((smallEtalePushforward i).map α) ≫
        (higherDirectImagePushforwardIso i f G' (n + 1)).hom =
      (higherDirectImagePushforwardIso i f G (n + 1)).hom ≫
        (higherDirectImage (i ≫ f) (n + 1)).map α := by
  let R := injectiveResolution G
  let R' := injectiveResolution G'
  let φ : InjectiveResolution.Hom R R' α := descHom α
  let a := higherDirectImageIsoHomology f (N18.pushResolution i R) n
  let a' := higherDirectImageIsoHomology f (N18.pushResolution i R') n
  let b := higherDirectImageIsoHomology (i ≫ f) R n
  let b' := higherDirectImageIsoHomology (i ≫ f) R' n
  let e := NatIso.mapHomologicalComplex (smallEtalePushforwardComp i f) (ComplexShape.up ℕ)
  let hE := HomologicalComplex.homologyMap (e.hom.app R.cocomplex) (n + 1)
  let hE' := HomologicalComplex.homologyMap (e.hom.app R'.cocomplex) (n + 1)
  let h₁ := HomologicalComplex.homologyMap
    (((smallEtalePushforward f).mapHomologicalComplex (ComplexShape.up ℕ)).map (pushResHom i φ).hom)
    (n + 1)
  let h₂ := HomologicalComplex.homologyMap
    (((smallEtalePushforward (i ≫ f)).mapHomologicalComplex (ComplexShape.up ℕ)).map φ.hom) (n + 1)
  let m := (higherDirectImage f (n + 1)).map ((smallEtalePushforward i).map α)
  let r := (higherDirectImage (i ≫ f) (n + 1)).map α
  have ha : m ≫ a'.hom = a.hom ≫ h₁ := higherDirectImageIsoHomology_naturality f (pushResHom i φ) n
  have hb : r ≫ b'.hom = b.hom ≫ h₂ := higherDirectImageIsoHomology_naturality (i ≫ f) φ n
  have hb' : b.inv ≫ r = h₂ ≫ b'.inv := by
    rw [Iso.inv_comp_eq, ← Category.assoc, ← hb, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  have he : h₁ ≫ hE' = hE ≫ h₂ := by
    have := congrArg (fun k ↦ HomologicalComplex.homologyMap k (n + 1)) (e.hom.naturality φ.hom)
    simp only [HomologicalComplex.homologyMap_comp] at this
    exact this
  change m ≫ (a'.hom ≫ hE' ≫ b'.inv) = (a.hom ≫ hE ≫ b.inv) ≫ r
  calc m ≫ (a'.hom ≫ hE' ≫ b'.inv) = (m ≫ a'.hom) ≫ hE' ≫ b'.inv := (Category.assoc _ _ _).symm
    _ = (a.hom ≫ h₁) ≫ hE' ≫ b'.inv := congrArg (fun k ↦ k ≫ hE' ≫ b'.inv) ha
    _ = a.hom ≫ (h₁ ≫ hE') ≫ b'.inv :=
      (Category.assoc _ _ _).trans (congrArg (a.hom ≫ ·) (Category.assoc _ _ _).symm)
    _ = a.hom ≫ (hE ≫ h₂) ≫ b'.inv := congrArg (fun k ↦ a.hom ≫ k ≫ b'.inv) he
    _ = a.hom ≫ hE ≫ (h₂ ≫ b'.inv) := congrArg (a.hom ≫ ·) (Category.assoc _ _ _)
    _ = a.hom ≫ hE ≫ (b.inv ≫ r) := congrArg (fun k ↦ a.hom ≫ hE ≫ k) hb'.symm
    _ = (a.hom ≫ hE ≫ b.inv) ≫ r :=
      (congrArg (a.hom ≫ ·) (Category.assoc _ _ _).symm).trans (Category.assoc _ _ _).symm

end Push

open WeilConjectures.P1Proper WeilConjectures.TraceFormula.Finiteness in

/-- `R^q f_* ∘ i_* ≅ R^q (i ≫ f)_*` for finite `i`. -/
def pushforwardLerayNat {D Y X : Scheme.{0}} (i : D ⟶ Y) [IsFinite i] (f : Y ⟶ X) :
    ∀ q, smallEtalePushforward i ⋙ higherDirectImage f q ≅ higherDirectImage (i ≫ f) q
  | 0 => Functor.isoWhiskerLeft (smallEtalePushforward i) (higherDirectImageZeroIso f) ≪≫
      smallEtalePushforwardComp i f ≪≫ (higherDirectImageZeroIso (i ≫ f)).symm
  | n + 1 => NatIso.ofComponents (fun G ↦ higherDirectImagePushforwardIso i f G (n + 1))
      (fun α ↦ pushforwardIso_naturality i f α n)

end WeilConjectures.PoincareDuality.FundSucc.LerayNat


