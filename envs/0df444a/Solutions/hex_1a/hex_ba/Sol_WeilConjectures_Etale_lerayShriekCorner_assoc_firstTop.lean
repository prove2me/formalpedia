-- Prove2me | solution 1 for WeilConjectures.Etale.lerayShriekCorner_assoc_firstTop
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-04T03:57:54.137658+00:00
-- url     : https://prove2.me/submissions/448f1540-f999-4a9c-9d79-5b50b2df0d0c

import Mathlib
import Theorems.hex_73.hex_78.Thm_WeilConjectures_Etale_lerayShriekCorner_app
import Theorems.hex_37.hex_78.Thm_WeilConjectures_Etale_lerayShriekCorner_firstTop_core

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.lerayShriekCorner_assoc_firstTop`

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


open WeilConjectures.PoincareDuality.TraceFK (lerayShriekAb LerayLevelDiagram shriekHigherNatIso derivedShriekHigher)

local notation "Hp" => DerivedCategory.Plus.homologyFunctor
local notation "Sp" => DerivedCategory.Plus.singleFunctor

namespace WeilConjectures.Etale

attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale

private theorem rs_outer {𝒮 𝒴 : Type*} [Category* 𝒮] [Category* 𝒴] (DK HK : 𝒴 ⥤ 𝒮) (σ : DK ⟶ HK)
    {A0 A1 A2 A3 A4 A5 A6 A7 A8 A9 A10 B2 B3 B4 : 𝒮} {y0 y0' y1 y1' y2 y3 y4 y5 z0 z1 : 𝒴}
    {a1 : A0 ⟶ A1} {τ1 : A1 ⟶ A2} {Ed1 : A2 ⟶ A3} {B1 : A3 ⟶ A4} {τ2 : A4 ⟶ A5} {U1 : A5 ⟶ A6}
    {s1 : A6 ⟶ A7} {s1i : A7 ⟶ A6} {τ3 : A6 ⟶ A8} {Ed2 : A8 ⟶ A9} {B2' : A9 ⟶ A10} {τ4 : A10 ⟶ DK.obj z0}
    {s4 : z0 ⟶ z1} {τ5 : A1 ⟶ B2} {Ed3 : B2 ⟶ B3} {B3' : B3 ⟶ B4} {τ6 : B4 ⟶ DK.obj y1} {u3 : y1 ⟶ y0}
    {ε4 : y0 ⟶ y0'} {a4 : y0' ⟶ y1'} {τ7 : y1' ⟶ y2} {Ed4 : y2 ⟶ y3} {B4' : y3 ⟶ y4} {τ8 : y4 ⟶ y5}
    {U4 : y5 ⟶ z0} (ηe : y1 ⟶ y1')
    (hs1 : s1 ≫ s1i = 𝟙 _) (hu3 : u3 ≫ ε4 ≫ a4 = ηe)
    (hcore : τ1 ≫ Ed1 ≫ B1 ≫ τ2 ≫ U1 ≫ τ3 ≫ Ed2 ≫ B2' ≫ τ4 =
      τ5 ≫ Ed3 ≫ B3' ≫ τ6 ≫ DK.map ((ηe ≫ τ7) ≫ Ed4 ≫ B4' ≫ τ8 ≫ U4)) :
    (a1 ≫ τ1 ≫ Ed1 ≫ B1 ≫ τ2 ≫ U1 ≫ s1) ≫ s1i ≫ τ3 ≫ Ed2 ≫ B2' ≫ τ4 ≫ DK.map s4 ≫ σ.app z1 =
      (a1 ≫ τ5 ≫ Ed3 ≫ B3' ≫ τ6 ≫ DK.map u3 ≫ σ.app y0) ≫
        HK.map (ε4 ≫ a4 ≫ τ7 ≫ Ed4 ≫ B4' ≫ τ8 ≫ U4 ≫ s4) ≫ 𝟙 _ := by
  have hn := σ.naturality (ε4 ≫ a4 ≫ τ7 ≫ Ed4 ≫ B4' ≫ τ8 ≫ U4 ≫ s4)
  rw [Category.comp_id]
  simp only [Category.assoc] at hn ⊢
  rw [← hn, reassoc_of% hs1, ← DK.map_comp_assoc, reassoc_of% hu3]
  simp only [DK.map_comp, Category.assoc] at hcore ⊢
  rw [reassoc_of% hcore]

private theorem rs_hu3 {𝒳 𝒴 𝒟 : Type*} [Category* 𝒳] [Category* 𝒴] [Category* 𝒟] (F H : ℕ → 𝒳 ⥤ 𝒴)
    (α : ∀ n, F n ≅ H n) (G : 𝒟 ⥤ 𝒳) {a b : ℕ} (h : a = b) (x : 𝒟) :
    (α a).hom.app (G.obj x) ≫ (eqToHom (congrArg (fun n ↦ G ⋙ H n) h)).app x ≫ (α b).inv.app (G.obj x) =
      eqToHom (congrArg (fun n ↦ (F n).obj (G.obj x)) h) := by
  subst h; simp

set_option backward.isDefEq.respectTransparency.types false in

/-- Associativity of Leray corners in degrees $(e,0,d)$ -/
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
      ((lerayShriekAb i₃ r₃).obj ((G ⋙ Sp _ 0).obj x))) = 0) :
    (lerayShriekCorner w j p k₁ q₁ i₁ r₁ hp hq₁ hr₁ h₁ d e ℓ hd₁ hS G hG ht₁).hom ≫
        (Functor.associator _ _ _).inv ≫
        (lerayShriekCorner w k₁ q₁ k q i₂ r₂ hq₁ hq hr₂ h₂ d 0 ℓ hd hS
          (G ⋙ RfShriek.higher i₁ r₁ (2 * e)) hG' ht₂).hom ≫
        (Functor.associator _ _ _).hom =
      (lerayShriekCorner w j p k q i₃ r₃ hp hq hr₃ h₃ d e ℓ hd hS G hG ht₃).hom ≫
        (Functor.associator _ _ _).inv ≫
        Functor.whiskerRight
          (eqToHom (congrArg (fun n ↦ G ⋙ RfShriek.higher i₃ r₃ n) (by omega : 2 * e = 2 * (0 + e))) ≫
            (lerayShriekCorner (k ≫ q ≫ w) i₃ r₃ i₂ r₂ i₁ r₁ hr₃ hr₂ hr₁ h₄ 0 e ℓ he₂ hE G hG
              ht₁).hom) (RfShriek.higher k q (2 * d)) ≫
        (Functor.associator _ _ _).hom ≫ Functor.whiskerLeft G (Functor.associator _ _ _).hom := by
  refine NatTrans.ext (funext fun x ↦ ?_)
  simp only [NatTrans.comp_app, Functor.associator_hom_app, Functor.associator_inv_app,
    Functor.whiskerRight_app, Functor.whiskerLeft_app, Category.id_comp, Category.comp_id]
  rw [lerayShriekCorner_app w j p k₁ q₁ i₁ r₁ hp hq₁ hr₁ h₁ d e ℓ hd₁ hS G hG ht₁ x,
    lerayShriekCorner_app w k₁ q₁ k q i₂ r₂ hq₁ hq hr₂ h₂ d 0 ℓ hd hS (G ⋙ RfShriek.higher i₁ r₁ (2 * e)) hG' ht₂ x,
    lerayShriekCorner_app w j p k q i₃ r₃ hp hq hr₃ h₃ d e ℓ hd hS G hG ht₃ x,
    lerayShriekCorner_app (k ≫ q ≫ w) i₃ r₃ i₂ r₂ i₁ r₁ hr₃ hr₂ hr₁ h₄ 0 e ℓ he₂ hE G hG ht₁ x]
  refine rs_outer (derivedShriekHigher k q ((2 * d : ℕ) : ℤ)) (RfShriek.higher k q (2 * d))
    (shriekHigherNatIso k q (2 * d)).hom
    (eqToHom (congrArg (fun n : ℕ ↦ (derivedShriekHigher i₃ r₃ (n : ℤ)).obj (G.obj x))
      (by ring : 2 * e = 2 * (0 + e)))) ?_ ?_ ?_
  · exact Iso.hom_inv_id_app _ _
  · exact rs_hu3 (fun n : ℕ ↦ derivedShriekHigher i₃ r₃ (n : ℤ)) (fun n ↦ RfShriek.higher i₃ r₃ n)
      (fun n ↦ shriekHigherNatIso i₃ r₃ n) G (by ring) x
  · exact lerayShriekCorner_firstTop_core w j p i₁ r₁ k₁ q₁ i₂ r₂ k q i₃ r₃ hp hr₁ hq₁ hr₂ hq hr₃ h₁ h₂ h₃ h₄ d e ℓ
      hd₁ hd he₂ hS hE G hG hG' ht₁ ht₂ ht₃ x

end WeilConjectures.Etale
end

end
