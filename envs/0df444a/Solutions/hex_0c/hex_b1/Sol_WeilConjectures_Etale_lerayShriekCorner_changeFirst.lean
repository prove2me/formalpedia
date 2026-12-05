-- Prove2me | solution 1 for WeilConjectures.Etale.lerayShriekCorner_changeFirst
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-04T09:02:39.128983+00:00
-- url     : https://prove2.me/submissions/361b5fab-8ea7-4ef6-98e9-c9668812c3fa

import Mathlib
import Definitions.hex_f5.hex_e3.Def_WeilConjectures_Etale_ShriekHigherOHeavy
import Theorems.hex_39.hex_75.Thm_WeilConjectures_Etale_lerayProjectiveCompositionNatIso_changeFirst
import Theorems.hex_10.hex_09.Thm_WeilConjectures_Etale_lerayProjectiveEdgeNatIso_app
import Theorems.hex_73.hex_78.Thm_WeilConjectures_Etale_lerayShriekCorner_app
import Theorems.hex_37.hex_cb.Thm_WeilConjectures_Etale_lerayShriekTopReadNatIso_crossNatural

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.lerayShriekCorner_changeFirst`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false
noncomputable section
set_option backward.isDefEq.respectTransparency false

open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale
open WeilConjectures.TraceFormula.Additivity (LocallyProjective)
open WeilConjectures.PoincareDuality.TraceFK (lerayShriekAb LerayLevelDiagram lerayIndependentNatIso shriekHigherNatIso derivedShriekHigher)

namespace WeilConjectures.Etale

attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale

set_option backward.isDefEq.respectTransparency.types false in

theorem lerayIndependentHigher_hom_app {K : Type} [Field K] [PerfectField K] {X P Q S : Scheme.{0}}
    (w : S ⟶ Spec (.of K))
    (j : X ⟶ P) [IsOpenImmersion j] (p : P ⟶ S) [IsProper p]
    (k : X ⟶ Q) [IsOpenImmersion k] (q : Q ⟶ S) [IsProper q]
    [LocallyOfFiniteType (p ≫ w)] [LocallyOfFiniteType (q ≫ w)]
    [TopologicalSpace.NoetherianSpace X]
    (hp : LocallyProjective K p) (hq : LocallyProjective K q) (h : j ≫ p = k ≫ q)
    {D : Type} [Category D] (G : D ⥤ SmallEtaleAbelianSheaf X)
    (hG : LerayLevelDiagram (G ⋙ DerivedCategory.Plus.singleFunctor (SmallEtaleAbelianSheaf X) 0)) (n : ℕ)
    (x : D) :
    (lerayIndependentHigher w j p k q hp hq h G hG n).hom.app x =
      (shriekHigherNatIso j p n).inv.app (G.obj x) ≫
        (DerivedCategory.Plus.homologyFunctor (SmallEtaleAbelianSheaf S) (n : ℤ)).map
          ((lerayIndependentNatIso w j p k q hp hq h
            (G ⋙ DerivedCategory.Plus.singleFunctor (SmallEtaleAbelianSheaf X) 0) hG).hom.app x) ≫
        (shriekHigherNatIso k q n).hom.app (G.obj x) := by
  have e : (lerayIndependentHigher w j p k q hp hq h G hG n).hom.app x =
      (shriekHigherO j p n).inv.app (G.obj x) ≫
        (DerivedCategory.Plus.homologyFunctor (SmallEtaleAbelianSheaf S) (n : ℤ)).map
          ((lerayIndependentO w j p k q hp hq h
            (G ⋙ DerivedCategory.Plus.singleFunctor (SmallEtaleAbelianSheaf X) 0) hG).hom.app x) ≫
        (shriekHigherO k q n).hom.app (G.obj x) := rfl
  rw [e, shriekHigherO_def, shriekHigherO_def, lerayIndependentO_def]

end WeilConjectures.Etale
end

end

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
open WeilConjectures.PoincareDuality.TraceFK (lerayShriekAb LerayLevelDiagram lerayProjectiveEdgeNatIso lerayProjectiveCompositionNatIso lerayShriekTopReadNatIso exactPlusSingleNatIso exactPlusHomologyNatIso shriekHigherNatIso derivedShriekHigher lerayIndependentNatIso)

local notation "Hp" => DerivedCategory.Plus.homologyFunctor
local notation "Sp" => DerivedCategory.Plus.singleFunctor

namespace WeilConjectures.Etale

attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale

local instance racShriekLimits {X Y : Scheme.{0}} (j : X ⟶ Y) [IsOpenImmersion j] :
    PreservesFiniteLimits (shriek j) := RfShriek.preservesFiniteLimits_shriek j

private lemma shriek_isLE' {X P : Scheme.{0}} (j : X ⟶ P) [IsOpenImmersion j]
    (L : DerivedCategory.Plus (SmallEtaleAbelianSheaf X)) (e : ℤ) [L.IsLE e] :
    ((pullPlus (shriek j)).obj L).IsLE e := by
  let M := (pullPlus (shriek j)).obj L
  apply (M.isLE_ι_obj_iff e).1
  rw [DerivedCategory.isLE_iff]
  intro i hi
  exact ((shriek j).map_isZero (DerivedCategory.Plus.isZero_homology_of_isLE L e i hi)).of_iso
    ((exactPlusHomologyNatIso (shriek j) i).app L)

private lemma hp_shift {𝒜 : Type*} [Category* 𝒜] [Abelian 𝒜] [HasDerivedCategory 𝒜] {m n : ℤ} (h : m = n)
    {A B : DerivedCategory.Plus 𝒜} (g : A ⟶ B) :
    (Hp 𝒜 m).map g ≫ eqToHom (by rw [h]) = eqToHom (by rw [h]) ≫ (Hp 𝒜 n).map g := by
  subst h
  simp

private lemma map_nat {𝒜 ℬ 𝒮 : Type*} [Category* 𝒜] [Category* ℬ] [Category* 𝒮] {P Q : 𝒜 ⥤ ℬ} (α : P ⟶ Q)
    (F : ℬ ⥤ 𝒮) {A B : 𝒜} (g : A ⟶ B) :
    (P ⋙ F).map g ≫ F.map (α.app B) = F.map (α.app A) ≫ (Q ⋙ F).map g := by
  simp only [Functor.comp_map, ← Functor.map_comp, α.naturality]

private lemma ladder7 {𝒞 : Type*} [Category* 𝒞] {a₀ a₁ a₂ a₃ a₄ a₅ a₆ a₇ b₀ b₁ b₂ b₃ b₄ b₅ b₆ b₇ : 𝒞}
    (l₁ : a₀ ⟶ a₁) (l₂ : a₁ ⟶ a₂) (l₃ : a₂ ⟶ a₃) (l₄ : a₃ ⟶ a₄) (l₅ : a₄ ⟶ a₅) (l₆ : a₅ ⟶ a₆) (l₇ : a₆ ⟶ a₇)
    (r₁ : b₀ ⟶ b₁) (r₂ : b₁ ⟶ b₂) (r₃ : b₂ ⟶ b₃) (r₄ : b₃ ⟶ b₄) (r₅ : b₄ ⟶ b₅) (r₆ : b₅ ⟶ b₆) (r₇ : b₆ ⟶ b₇)
    (v₀ : a₀ ⟶ b₀) (v₁ : a₁ ⟶ b₁) (v₂ : a₂ ⟶ b₂) (v₃ : a₃ ⟶ b₃) (v₄ : a₄ ⟶ b₄) (v₅ : a₅ ⟶ b₅) (v₆ : a₆ ⟶ b₆)
    (v₇ : a₇ ⟶ b₇)
    (s₁ : v₀ ≫ r₁ = l₁ ≫ v₁) (s₂ : v₁ ≫ r₂ = l₂ ≫ v₂) (s₃ : v₂ ≫ r₃ = l₃ ≫ v₃) (s₄ : v₃ ≫ r₄ = l₄ ≫ v₄)
    (s₅ : v₄ ≫ r₅ = l₅ ≫ v₅) (s₆ : v₅ ≫ r₆ = l₆ ≫ v₆) (s₇ : v₆ ≫ r₇ = l₇ ≫ v₇) :
    v₀ ≫ r₁ ≫ r₂ ≫ r₃ ≫ r₄ ≫ r₅ ≫ r₆ ≫ r₇ = l₁ ≫ l₂ ≫ l₃ ≫ l₄ ≫ l₅ ≫ l₆ ≫ l₇ ≫ v₇ := by
  rw [reassoc_of% s₁, reassoc_of% s₂, reassoc_of% s₃, reassoc_of% s₄, reassoc_of% s₅, reassoc_of% s₆, s₇]

set_option backward.isDefEq.respectTransparency.types false in
private lemma changeFirst_app {K : Type} [Field K] [PerfectField K]
    {X Y S P Q M M' : Scheme.{0}} (w : S ⟶ Spec (.of K))
    (j : X ⟶ P) [IsOpenImmersion j] (p : P ⟶ S) [IsProper p]
    (k : Y ⟶ Q) [IsOpenImmersion k] (q : Q ⟶ S) [IsProper q]
    (i : X ⟶ M) [IsOpenImmersion i] (r : M ⟶ Y) [IsProper r]
    (i' : X ⟶ M') [IsOpenImmersion i'] (r' : M' ⟶ Y) [IsProper r']
    [LocallyOfFiniteType (p ≫ w)] [LocallyOfFiniteType (q ≫ w)]
    [l₁ : LocallyOfFiniteType (r ≫ k ≫ q ≫ w)] [l₂ : LocallyOfFiniteType (r' ≫ k ≫ q ≫ w)]
    [TopologicalSpace.NoetherianSpace X]
    (hp : LocallyProjective K p) (hq : LocallyProjective K q) (hr : LocallyProjective K r)
    (hr' : LocallyProjective K r') (hf : i ≫ r = i' ≫ r')
    (h : j ≫ p = ((i ≫ r) ≫ k) ≫ q) (h' : j ≫ p = ((i' ≫ r') ≫ k) ≫ q) {D : Type} [Category D]
    (E : D ⥤ DerivedCategory.Plus (SmallEtaleAbelianSheaf X)) (hE : LerayLevelDiagram E) (x : D) :
    (lerayProjectiveCompositionNatIso w j p k q i' r' hp hq hr' h' E hE).hom.app x =
      (lerayProjectiveCompositionNatIso w j p k q i r hp hq hr h E hE).hom.app x ≫
        (lerayShriekAb k q).map ((lerayIndependentNatIso (k ≫ (q ≫ w)) i r i' r' hr hr' hf E hE).hom.app x) := by
  obtain rfl : l₁ = locallyOfFiniteType_comp r (k ≫ q ≫ w) := Subsingleton.elim _ _
  obtain rfl : l₂ = locallyOfFiniteType_comp r' (k ≫ q ≫ w) := Subsingleton.elim _ _
  rw [lerayProjectiveCompositionNatIso_changeFirst w j p k q i r i' r' hp hq hr hr' hf h h' E hE]
  simp only [Iso.trans_hom, NatTrans.comp_app, Iso.symm_hom, Functor.associator_inv_app,
    Functor.associator_hom_app, Functor.isoWhiskerRight_hom, Functor.whiskerRight_app, Category.id_comp,
    Category.comp_id]

private lemma edge_abs {D 𝒳 𝒴 𝒮 𝒜Y 𝒜Q 𝒬 𝒜S : Type*} [Category* D] [Category* 𝒳] [Category* 𝒴] [Category* 𝒮]
    [Category* 𝒜Y] [Category* 𝒜Q] [Category* 𝒬] [Category* 𝒜S]
    (E : D ⥤ 𝒳) (L₁ L₂ : 𝒳 ⥤ 𝒴) (Lk : 𝒴 ⥤ 𝒮) (Ljp : 𝒳 ⥤ 𝒮) (H : 𝒮 ⥤ 𝒜S) (HY : 𝒴 ⥤ 𝒜Y)
    (Sk : 𝒜Y ⥤ 𝒜Q) (Sq : 𝒜Q ⥤ 𝒬) (dP : 𝒬 ⥤ 𝒮) (H0 : 𝒮 ⥤ 𝒜S)
    (μ₁ : E ⋙ Ljp ≅ E ⋙ L₁ ⋙ Lk) (μ₂ : E ⋙ Ljp ≅ E ⋙ L₂ ⋙ Lk)
    (τ₁ : (E ⋙ L₁) ⋙ Lk ⋙ H ≅ (E ⋙ L₁) ⋙ HY ⋙ Sk ⋙ Sq ⋙ dP ⋙ H0)
    (τ₂ : (E ⋙ L₂) ⋙ Lk ⋙ H ≅ (E ⋙ L₂) ⋙ HY ⋙ Sk ⋙ Sq ⋙ dP ⋙ H0)
    (ε₁ : E ⋙ Ljp ⋙ H ≅ E ⋙ L₁ ⋙ HY ⋙ Sk ⋙ Sq ⋙ dP ⋙ H0)
    (ε₂ : E ⋙ Ljp ⋙ H ≅ E ⋙ L₂ ⋙ HY ⋙ Sk ⋙ Sq ⋙ dP ⋙ H0)
    (ι : E ⋙ L₁ ≅ E ⋙ L₂) (x : D)
    (e₂ : ε₂.hom.app x = H.map (μ₂.hom.app x) ≫ τ₂.hom.app x)
    (e₁ : ε₁.hom.app x = H.map (μ₁.hom.app x) ≫ τ₁.hom.app x)
    (hc : μ₂.hom.app x = μ₁.hom.app x ≫ Lk.map (ι.hom.app x))
    (hn : τ₁.hom.app x ≫ H0.map (dP.map (Sq.map (Sk.map (HY.map (ι.hom.app x))))) =
      H.map (Lk.map (ι.hom.app x)) ≫ τ₂.hom.app x) (g : _ ⟶ _)
    (hg : g = H0.map (dP.map (Sq.map (Sk.map (HY.map (ι.hom.app x)))))) :
    ε₂.hom.app x = ε₁.hom.app x ≫ g := by
  rw [hg, e₂, e₁, hc, Functor.map_comp, Category.assoc, Category.assoc, hn]

set_option backward.isDefEq.respectTransparency.types false in

private lemma edge_changeFirst {K : Type} [Field K] [PerfectField K] {X Y S P Q M M' : Scheme.{0}}
    (w : S ⟶ Spec (.of K))
    (j : X ⟶ P) [IsOpenImmersion j] (p : P ⟶ S) [IsProper p]
    (k : Y ⟶ Q) [IsOpenImmersion k] (q : Q ⟶ S) [IsProper q]
    (i : X ⟶ M) [IsOpenImmersion i] (r : M ⟶ Y) [IsProper r]
    (i' : X ⟶ M') [IsOpenImmersion i'] (r' : M' ⟶ Y) [IsProper r']
    [LocallyOfFiniteType (p ≫ w)] [LocallyOfFiniteType (q ≫ w)]
    [LocallyOfFiniteType (r ≫ k ≫ q ≫ w)] [LocallyOfFiniteType (r' ≫ k ≫ q ≫ w)]
    [TopologicalSpace.NoetherianSpace X] [IsLocallyNoetherian S]
    (hp : LocallyProjective K p) (hq : LocallyProjective K q) (hr : LocallyProjective K r)
    (hr' : LocallyProjective K r') (hf : i ≫ r = i' ≫ r')
    (h : j ≫ p = ((i ≫ r) ≫ k) ≫ q) (h' : j ≫ p = ((i' ≫ r') ≫ k) ≫ q) (d e ℓ : ℕ)
    (hd : ∀ s : S, topologicalKrullDim ↥((k ≫ q).base ⁻¹' {s}) ≤ d) (hS : IsUnit (ℓ : Γ(S, ⊤)))
    {D : Type} [Category D] (E : D ⥤ DerivedCategory.Plus (SmallEtaleAbelianSheaf X))
    (hE : LerayLevelDiagram E)
    [hB : ∀ x, ((lerayShriekAb i r).obj (E.obj x)).IsLE (e : ℤ)]
    [hB' : ∀ x, ((lerayShriekAb i' r').obj (E.obj x)).IsLE (e : ℤ)]
    (ht : ∀ (x : D) (a : ℤ), ∃ N : ℕ, (ℓ ^ N) • 𝟙 ((Hp _ a).obj ((lerayShriekAb i r).obj (E.obj x))) = 0)
    (ht' : ∀ (x : D) (a : ℤ), ∃ N : ℕ, (ℓ ^ N) • 𝟙 ((Hp _ a).obj ((lerayShriekAb i' r').obj (E.obj x))) = 0)
    (x : D) (f : (E ⋙ lerayShriekAb i r).obj x ⟶ (E ⋙ lerayShriekAb i' r').obj x)
    (hf₀ : f = (lerayIndependentNatIso (k ≫ (q ≫ w)) i r i' r' hr hr' hf E hE).hom.app x) (g : _ ⟶ _)
    (hg : g = (Hp (SmallEtaleAbelianSheaf S) (2 * (d : ℤ))).map ((derivedPush q).map
          ((Sp (SmallEtaleAbelianSheaf Q) 0).map ((shriek k).map ((Hp (SmallEtaleAbelianSheaf Y) (e : ℤ)).map f))))) :
    haveI : ∀ x, ((E ⋙ lerayShriekAb i r).obj x).IsLE (e : ℤ) := hB
    haveI : ∀ x, ((E ⋙ lerayShriekAb i' r').obj x).IsLE (e : ℤ) := hB'
    (lerayProjectiveEdgeNatIso w j p k q i' r' hp hq hr' h' d e ℓ hd hS E hE ht').hom.app x =
      (lerayProjectiveEdgeNatIso w j p k q i r hp hq hr h d e ℓ hd hS E hE ht).hom.app x ≫ g := by
  subst hf₀
  haveI : ∀ x, ((E ⋙ lerayShriekAb i r).obj x).IsLE (e : ℤ) := hB
  haveI : ∀ x, ((E ⋙ lerayShriekAb i' r').obj x).IsLE (e : ℤ) := hB'
  haveI : ∀ x, (((E ⋙ lerayShriekAb i r) ⋙ pullPlus (shriek k)).obj x).IsLE (e : ℤ) :=
    fun x ↦ shriek_isLE' k _ _
  haveI : ∀ x, (((E ⋙ lerayShriekAb i' r') ⋙ pullPlus (shriek k)).obj x).IsLE (e : ℤ) :=
    fun x ↦ shriek_isLE' k _ _
  have hc := changeFirst_app w j p k q i r i' r' hp hq hr hr' hf h h' E hE x
  have hn := lerayShriekTopReadNatIso_crossNatural k q hq d ℓ hd hS (E ⋙ lerayShriekAb i r)
    (E ⋙ lerayShriekAb i' r') e ht ht' x x
    ((lerayIndependentNatIso (k ≫ (q ≫ w)) i r i' r' hr hr' hf E hE).hom.app x)
  exact (edge_abs E (lerayShriekAb i r) (lerayShriekAb i' r') (lerayShriekAb k q) (lerayShriekAb j p)
    (Hp (SmallEtaleAbelianSheaf S) ((e : ℤ) + 2 * (d : ℤ))) (Hp (SmallEtaleAbelianSheaf Y) (e : ℤ)) (shriek k)
    (Sp (SmallEtaleAbelianSheaf Q) 0) (derivedPush q) (Hp (SmallEtaleAbelianSheaf S) (2 * (d : ℤ)))
    (lerayProjectiveCompositionNatIso w j p k q i r hp hq hr h E hE)
    (lerayProjectiveCompositionNatIso w j p k q i' r' hp hq hr' h' E hE)
    (lerayShriekTopReadNatIso k q hq d ℓ hd hS (E ⋙ lerayShriekAb i r) e ht)
    (lerayShriekTopReadNatIso k q hq d ℓ hd hS (E ⋙ lerayShriekAb i' r') e ht')
    (lerayProjectiveEdgeNatIso w j p k q i r hp hq hr h d e ℓ hd hS E hE ht)
    (lerayProjectiveEdgeNatIso w j p k q i' r' hp hq hr' h' d e ℓ hd hS E hE ht')
    (lerayIndependentNatIso (k ≫ (q ≫ w)) i r i' r' hr hr' hf E hE) x
    (lerayProjectiveEdgeNatIso_app w j p k q i' r' hp hq hr' h' d e ℓ hd hS E hE ht' x)
    (lerayProjectiveEdgeNatIso_app w j p k q i r hp hq hr h d e ℓ hd hS E hE ht x)
    hc hn g hg)

set_option maxHeartbeats 800000 in
set_option backward.isDefEq.respectTransparency.types false in

/-- Changing the first model in the Leray corner -/
theorem _root_.solution {K : Type} [Field K] [PerfectField K] {X Y S P Q M M' : Scheme.{0}}
    (w : S ⟶ Spec (.of K))
    (j : X ⟶ P) [IsOpenImmersion j] (p : P ⟶ S) [IsProper p]
    (k : Y ⟶ Q) [IsOpenImmersion k] (q : Q ⟶ S) [IsProper q]
    (i : X ⟶ M) [IsOpenImmersion i] (r : M ⟶ Y) [IsProper r]
    (i' : X ⟶ M') [IsOpenImmersion i'] (r' : M' ⟶ Y) [IsProper r']
    [LocallyOfFiniteType (p ≫ w)] [LocallyOfFiniteType (q ≫ w)]
    [LocallyOfFiniteType (r ≫ k ≫ q ≫ w)] [LocallyOfFiniteType (r' ≫ k ≫ q ≫ w)]
    [TopologicalSpace.NoetherianSpace X] [IsLocallyNoetherian S]
    (hp : LocallyProjective K p) (hq : LocallyProjective K q) (hr : LocallyProjective K r)
    (hr' : LocallyProjective K r') (hf : i ≫ r = i' ≫ r')
    (h : j ≫ p = ((i ≫ r) ≫ k) ≫ q) (h' : j ≫ p = ((i' ≫ r') ≫ k) ≫ q) (d e ℓ : ℕ)
    (hd : ∀ s : S, topologicalKrullDim ↥((k ≫ q).base ⁻¹' {s}) ≤ d) (hS : IsUnit (ℓ : Γ(S, ⊤)))
    {D : Type} [Category D] (G : D ⥤ SmallEtaleAbelianSheaf X)
    (hG : LerayLevelDiagram (G ⋙ Sp (SmallEtaleAbelianSheaf X) 0))
    [∀ x, ((lerayShriekAb i r).obj ((G ⋙ Sp _ 0).obj x)).IsLE ((2 * e : ℕ) : ℤ)]
    [∀ x, ((lerayShriekAb i' r').obj ((G ⋙ Sp _ 0).obj x)).IsLE ((2 * e : ℕ) : ℤ)]
    (ht : ∀ (x : D) (a : ℤ), ∃ N : ℕ, (ℓ ^ N) • 𝟙 ((Hp _ a).obj
      ((lerayShriekAb i r).obj ((G ⋙ Sp _ 0).obj x))) = 0)
    (ht' : ∀ (x : D) (a : ℤ), ∃ N : ℕ, (ℓ ^ N) • 𝟙 ((Hp _ a).obj
      ((lerayShriekAb i' r').obj ((G ⋙ Sp _ 0).obj x))) = 0) :
    lerayShriekCorner w j p k q i' r' hp hq hr' h' d e ℓ hd hS G hG ht' =
      lerayShriekCorner w j p k q i r hp hq hr h d e ℓ hd hS G hG ht ≪≫
        (Functor.associator G (RfShriek.higher i r (2 * e)) (RfShriek.higher k q (2 * d))).symm ≪≫
        Functor.isoWhiskerRight (lerayIndependentHigher (k ≫ q ≫ w) i r i' r' hr hr' hf G hG (2 * e))
          (RfShriek.higher k q (2 * d)) ≪≫
        Functor.associator G (RfShriek.higher i' r' (2 * e)) (RfShriek.higher k q (2 * d)) := by
  refine Iso.ext ?_
  ext x : 2
  simp only [Iso.trans_hom, NatTrans.comp_app, Iso.symm_hom, Functor.associator_inv_app,
    Functor.associator_hom_app, Functor.isoWhiskerRight_hom, Functor.whiskerRight_app, Category.id_comp,
    Category.comp_id]
  rw [lerayShriekCorner_app w j p k q i' r' hp hq hr' h' d e ℓ hd hS G hG ht' x,
    lerayShriekCorner_app w j p k q i r hp hq hr h d e ℓ hd hS G hG ht x]
  simp only [Category.assoc]
  let f := (lerayIndependentNatIso (k ≫ (q ≫ w)) i r i' r' hr hr' hf (G ⋙ Sp _ 0) hG).hom.app x
  refine Eq.trans (Category.id_comp _).symm ?_
  refine ladder7 _ _ _ _ _ _ _ _ _ _ _ _ _ _ (𝟙 _) (𝟙 _) (𝟙 _)
    ((Hp (SmallEtaleAbelianSheaf S) (2 * (d : ℤ))).map ((derivedPush q).map
      ((Sp (SmallEtaleAbelianSheaf Q) 0).map ((shriek k).map ((Hp (SmallEtaleAbelianSheaf Y) ((2 * e : ℕ) : ℤ)).map f)))))
    ((derivedPush q ⋙ Hp (SmallEtaleAbelianSheaf S) (2 * (d : ℤ))).map ((pullPlus (shriek k)).map
      ((Sp (SmallEtaleAbelianSheaf Y) 0).map ((Hp (SmallEtaleAbelianSheaf Y) ((2 * e : ℕ) : ℤ)).map f))))
    ((derivedShriekHigher k q ((2 * d : ℕ) : ℤ)).map ((Hp (SmallEtaleAbelianSheaf Y) ((2 * e : ℕ) : ℤ)).map f))
    ((derivedShriekHigher k q ((2 * d : ℕ) : ℤ)).map
      ((lerayIndependentHigher (k ≫ q ≫ w) i r i' r' hr hr' hf G hG (2 * e)).hom.app x))
    ((RfShriek.higher k q (2 * d)).map ((lerayIndependentHigher (k ≫ q ≫ w) i r i' r' hr hr' hf G hG (2 * e)).hom.app x))
    ?s₁ ?s₂ ?s₃ ?s₄ ?s₅ ?s₆ ?s₇
  case s₁ => simp
  case s₂ => simp
  case s₃ => as_aux_lemma =>
    simp only [Category.id_comp]
    exact edge_changeFirst w j p k q i r i' r' hp hq hr hr' hf h h' d (2 * e) ℓ hd hS (G ⋙ Sp _ 0) hG ht ht' x _ rfl _ rfl
  case s₄ => as_aux_lemma =>
    exact map_nat (exactPlusSingleNatIso (shriek k) 0).inv (derivedPush q ⋙ Hp (SmallEtaleAbelianSheaf S) (2 * (d : ℤ)))
      ((Hp (SmallEtaleAbelianSheaf Y) ((2 * e : ℕ) : ℤ)).map f)
  case s₅ => as_aux_lemma => exact hp_shift (by push_cast; ring) _
  case s₆ => as_aux_lemma =>
    rw [lerayIndependentHigher_hom_app]
    simp only [← Functor.map_comp, Iso.hom_inv_id_app_assoc]
    rfl
  case s₇ => as_aux_lemma => exact (shriekHigherNatIso k q (2 * d)).hom.naturality _

end WeilConjectures.Etale
end

end
