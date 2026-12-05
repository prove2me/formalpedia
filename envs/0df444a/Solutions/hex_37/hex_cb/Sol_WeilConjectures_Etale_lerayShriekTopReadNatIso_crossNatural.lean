-- Prove2me | solution 1 for WeilConjectures.Etale.lerayShriekTopReadNatIso_crossNatural
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T23:20:01.197365+00:00
-- url     : https://prove2.me/submissions/b1f423c8-d834-477b-a1c0-7d7b19b25394

import Mathlib
import Definitions.hex_9f.hex_02.Def_WeilConjectures_Etale_LerayShriekTopReadNatIsoCrossNaturalDefs
import Theorems.hex_5e.hex_4c.Thm_WeilConjectures_Etale_lerayShriekTopReadNatIso_hom_app
import Theorems.hex_92.hex_a0.Thm_WeilConjectures_Homological_topKappa_naturality

attribute [local instance] WeilConjectures.Etale.tnShriekLimits

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.lerayShriekTopReadNatIso_crossNatural`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale WeilConjectures.Homological
open WeilConjectures.TraceFormula.Additivity (pullPlus LocallyProjective)
open WeilConjectures.TraceFormula.Proj (derivedPush)
open WeilConjectures.PoincareDuality.TraceFK (exactPlusHomologyNatIso lerayShriekAb lerayShriekTopReadNatIso)

namespace WeilConjectures.Etale

attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale

private theorem topRead_nat_abs {C₁ C₂ 𝒜 ℬ : Type*} [Category* C₁] [Category* C₂] [Category* 𝒜]
    [Category* ℬ] (Pf : C₁ ⥤ C₂) (H H0 : C₂ ⥤ ℬ) (Se S0 : 𝒜 ⥤ C₁)
    (shift : Se ⋙ Pf ⋙ H ≅ S0 ⋙ Pf ⋙ H0)
    {Y₁ Y₂ : C₁} {M₁ M₂ N₁ N₂ : 𝒜} (κ₁ : Y₁ ⟶ Se.obj M₁) (κ₂ : Y₂ ⟶ Se.obj M₂) (c₁ : M₁ ⟶ N₁)
    (c₂ : M₂ ⟶ N₂) (f : Y₁ ⟶ Y₂) (m : M₁ ⟶ M₂) (g : N₁ ⟶ N₂)
    (hk : κ₁ ≫ Se.map m = f ≫ κ₂) (hc : m ≫ c₂ = c₁ ≫ g) :
    (H.map (Pf.map (κ₁ ≫ Se.map c₁)) ≫ shift.hom.app N₁) ≫ H0.map (Pf.map (S0.map g)) =
      H.map (Pf.map f) ≫ H.map (Pf.map (κ₂ ≫ Se.map c₂)) ≫ shift.hom.app N₂ := by
  have hs := shift.hom.naturality g
  simp only [Functor.comp_map] at hs
  have key : (κ₁ ≫ Se.map c₁) ≫ Se.map g = f ≫ κ₂ ≫ Se.map c₂ := by
    rw [Category.assoc, ← Se.map_comp, ← hc, Se.map_comp, reassoc_of% hk]
  rw [Category.assoc, ← hs, ← Category.assoc, ← H.map_comp, ← Pf.map_comp, key, Pf.map_comp, H.map_comp,
    Category.assoc]

set_option backward.isDefEq.respectTransparency.types false in

/-- Cross naturality of the top-degree edge isomorphism -/
theorem _root_.solution {K : Type} [Field K] [PerfectField K]
    {X P S : Scheme.{0}} (j : X ⟶ P) [IsOpenImmersion j] (p : P ⟶ S)
    [IsLocallyNoetherian S] [IsProper p] (hp : LocallyProjective K p)
    (d ℓ : ℕ) (hd : ∀ s : S, topologicalKrullDim ↥((j ≫ p).base ⁻¹' {s}) ≤ d)
    (hℓ : IsUnit (ℓ : Γ(S, ⊤))) {D D' : Type*} [Category* D] [Category* D']
    (F₁ : D ⥤ DerivedCategory.Plus (SmallEtaleAbelianSheaf X))
    (F₂ : D' ⥤ DerivedCategory.Plus (SmallEtaleAbelianSheaf X)) (e : ℕ)
    [∀ x, (F₁.obj x).IsLE (e : ℤ)] [∀ x, ((F₁ ⋙ pullPlus (shriek j)).obj x).IsLE (e : ℤ)]
    [∀ x, (F₂.obj x).IsLE (e : ℤ)] [∀ x, ((F₂ ⋙ pullPlus (shriek j)).obj x).IsLE (e : ℤ)]
    (h₁ : ∀ (x : D) (i : ℤ), ∃ N : ℕ,
      (ℓ ^ N) • 𝟙 ((DerivedCategory.Plus.homologyFunctor _ i).obj (F₁.obj x)) = 0)
    (h₂ : ∀ (x : D') (i : ℤ), ∃ N : ℕ,
      (ℓ ^ N) • 𝟙 ((DerivedCategory.Plus.homologyFunctor _ i).obj (F₂.obj x)) = 0)
    (x : D) (x' : D') (f : F₁.obj x ⟶ F₂.obj x') :
    (lerayShriekTopReadNatIso j p hp d ℓ hd hℓ F₁ e h₁).hom.app x ≫
        (DerivedCategory.Plus.homologyFunctor _ (2 * (d : ℤ))).map ((derivedPush p).map
          ((DerivedCategory.Plus.singleFunctor _ 0).map ((shriek j).map
            ((DerivedCategory.Plus.homologyFunctor _ (e : ℤ)).map f)))) =
      (DerivedCategory.Plus.homologyFunctor _ ((e : ℤ) + 2 * (d : ℤ))).map ((lerayShriekAb j p).map f) ≫
        (lerayShriekTopReadNatIso j p hp d ℓ hd hℓ F₂ e h₂).hom.app x' := by
  have hL : (lerayShriekAb j p).map f = (derivedPush p).map ((pullPlus (shriek j)).map f) := rfl
  rw [lerayShriekTopReadNatIso_hom_app, lerayShriekTopReadNatIso_hom_app, hL]
  exact topRead_nat_abs (derivedPush p) _ _ _ _ (topReadShiftIso (smallEtalePushforward p) e d) _ _ _ _
    ((pullPlus (shriek j)).map f) _ _
    (topKappa_naturality (F₁ ⋙ pullPlus (shriek j)) (F₂ ⋙ pullPlus (shriek j)) (e : ℤ) x x'
      ((pullPlus (shriek j)).map f))
    ((exactPlusHomologyNatIso (shriek j) (e : ℤ)).hom.naturality f)

end WeilConjectures.Etale
end

end
