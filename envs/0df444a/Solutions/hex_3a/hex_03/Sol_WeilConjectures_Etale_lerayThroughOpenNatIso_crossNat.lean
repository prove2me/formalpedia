-- Prove2me | solution 1 for WeilConjectures.Etale.lerayThroughOpenNatIso_crossNat
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T17:26:09.481832+00:00
-- url     : https://prove2.me/submissions/3aca7718-fd9b-4b82-a38d-e5f81b0737a7

import Mathlib
import Definitions.hex_6f.hex_5f.Def_WeilConjectures_PoincareDuality_TraceFKLerayProjectiveCompositionNatHeavy
import Theorems.hex_0d.hex_79.Thm_WeilConjectures_Etale_lerayOpenExchangeNatIso_crossNat

attribute [local instance] WeilConjectures.Etale.bc5e10aShriekLimits

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.lerayThroughOpenNatIso_crossNat`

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
open WeilConjectures.TraceFormula.Additivity (pullPlus LocallyProjective)
open WeilConjectures.TraceFormula.Proj (derivedPush)
open WeilConjectures.PoincareDuality.TraceFK (lerayShriekAb LerayLevelDiagram lerayOpenExchangeNatIso derivedPushCompositionNatIso)

open private WeilConjectures.PoincareDuality.TraceFK.lerayThroughOpenNatIso from Definitions.hex_6f.hex_5f.Def_WeilConjectures_PoincareDuality_TraceFKLerayProjectiveCompositionNatHeavy

namespace WeilConjectures.Etale

attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale

section Abstract

variable {D₁ D₂ C A : Type*} [Category* D₁] [Category* D₂] [Category* C] [Category* A]

private theorem inv_square {E₁ : D₁ ⥤ C} {E₂ : D₂ ⥤ C} {F G : C ⥤ A} (α₁ : E₁ ⋙ F ≅ E₁ ⋙ G)
    (α₂ : E₂ ⋙ F ≅ E₂ ⋙ G) {x₁ : D₁} {x₂ : D₂} (f : E₁.obj x₁ ⟶ E₂.obj x₂)
    (h : α₁.hom.app x₁ ≫ G.map f = F.map f ≫ α₂.hom.app x₂) :
    α₁.inv.app x₁ ≫ F.map f = G.map f ≫ α₂.inv.app x₂ := by
  have := congrArg (fun t => α₁.inv.app x₁ ≫ t ≫ α₂.inv.app x₂) h
  simp only [Category.assoc, Iso.inv_hom_id_app_assoc, Iso.hom_inv_id_app] at this
  erw [Category.comp_id] at this
  exact this.symm

end Abstract

private theorem thr_abstract {D₁ D₂ C₀ Tb M N R : Type*} [Category* D₁] [Category* D₂] [Category* C₀]
    [Category* Tb] [Category* M] [Category* N] [Category* R]
    (J : C₀ ⥤ Tb) (B : Tb ⥤ M) (F : M ⥤ N) (Pbq : Tb ⥤ N) (L : C₀ ⥤ R) (G : R ⥤ M)
    (γ : Pbq ≅ B ⋙ F) (E₁ : D₁ ⥤ C₀) (E₂ : D₂ ⥤ C₀)
    (c₁ : E₁ ⋙ L ⋙ G ≅ E₁ ⋙ (J ⋙ B)) (c₂ : E₂ ⋙ L ⋙ G ≅ E₂ ⋙ (J ⋙ B))
    (t₁ : E₁ ⋙ (J ⋙ Pbq) ≅ E₁ ⋙ L ⋙ (G ⋙ F))
    (ht₁ : t₁ = Functor.isoWhiskerLeft E₁ (Functor.isoWhiskerLeft J γ ≪≫ (Functor.associator J B F).symm) ≪≫
      (Functor.associator E₁ (J ⋙ B) F).symm ≪≫
      Functor.isoWhiskerRight (c₁.symm ≪≫ (Functor.associator E₁ L G).symm) F ≪≫
      Functor.associator (E₁ ⋙ L) G F ≪≫ Functor.associator E₁ L (G ⋙ F))
    (t₂ : E₂ ⋙ (J ⋙ Pbq) ≅ E₂ ⋙ L ⋙ (G ⋙ F))
    (ht₂ : t₂ = Functor.isoWhiskerLeft E₂ (Functor.isoWhiskerLeft J γ ≪≫ (Functor.associator J B F).symm) ≪≫
      (Functor.associator E₂ (J ⋙ B) F).symm ≪≫
      Functor.isoWhiskerRight (c₂.symm ≪≫ (Functor.associator E₂ L G).symm) F ≪≫
      Functor.associator (E₂ ⋙ L) G F ≪≫ Functor.associator E₂ L (G ⋙ F))
    {x₁ : D₁} {x₂ : D₂} (f : E₁.obj x₁ ⟶ E₂.obj x₂)
    (hc : c₁.hom.app x₁ ≫ (J ⋙ B).map f = (L ⋙ G).map f ≫ c₂.hom.app x₂) :
    t₁.hom.app x₁ ≫ (L ⋙ G ⋙ F).map f = (J ⋙ Pbq).map f ≫ t₂.hom.app x₂ := by
  subst ht₁ ht₂
  have hinv : c₁.inv.app x₁ ≫ G.map (L.map f) = (J ⋙ B).map f ≫ c₂.inv.app x₂ :=
    inv_square c₁ c₂ f hc
  have nγ := γ.hom.naturality (J.map f)
  simp only [Functor.comp_map] at nγ
  simp only [Iso.trans_hom, Iso.symm_hom, NatTrans.comp_app, Functor.isoWhiskerLeft_hom,
    Functor.whiskerLeft_app, Functor.isoWhiskerRight_hom, Functor.whiskerRight_app,
    Functor.associator_hom_app, Functor.associator_inv_app, Functor.comp_map, Category.id_comp,
    Category.comp_id, Category.assoc]
  rw [reassoc_of% nγ]
  congr 1
  rw [← Functor.map_comp, ← Functor.map_comp]
  exact congrArg F.map hinv

set_option backward.isDefEq.respectTransparency.types false in

/-- Cross naturality of the comparison through an open subset -/
theorem _root_.solution {K : Type} [Field K] [PerfectField K]
    {X T P Q Y S : Scheme.{0}} (t : T ⟶ P) [IsOpenImmersion t] (s : T ⟶ Y)
    (b : P ⟶ Q) [IsProper b] (hb : LocallyProjective K b) (k : Y ⟶ Q)
    [IsOpenImmersion k] (H : IsPullback t s b k) (v : X ⟶ T) [IsOpenImmersion v]
    (q : Q ⟶ S) {D₁ D₂ : Type*} [Category* D₁] [Category* D₂]
    (E₁ : D₁ ⥤ DerivedCategory.Plus (SmallEtaleAbelianSheaf X)) (hE₁ : LerayLevelDiagram E₁)
    (E₂ : D₂ ⥤ DerivedCategory.Plus (SmallEtaleAbelianSheaf X)) (hE₂ : LerayLevelDiagram E₂)
    {x₁ : D₁} {x₂ : D₂} (f : E₁.obj x₁ ⟶ E₂.obj x₂) :
    (WeilConjectures.PoincareDuality.TraceFK.lerayThroughOpenNatIso t s b hb k H v q E₁ hE₁).hom.app x₁ ≫
        (lerayShriekAb v s ⋙ lerayShriekAb k q).map f =
      (lerayShriekAb (v ≫ t) (b ≫ q)).map f ≫
        (WeilConjectures.PoincareDuality.TraceFK.lerayThroughOpenNatIso t s b hb k H v q E₂ hE₂).hom.app x₂ := by
  exact thr_abstract (pullPlus (shriek (v ≫ t))) (derivedPush b) (derivedPush q) (derivedPush (b ≫ q))
    (lerayShriekAb v s) (pullPlus (shriek k)) (derivedPushCompositionNatIso b q) E₁ E₂
    (lerayOpenExchangeNatIso t s b hb k H v E₁ hE₁) (lerayOpenExchangeNatIso t s b hb k H v E₂ hE₂)
    (WeilConjectures.PoincareDuality.TraceFK.lerayThroughOpenNatIso t s b hb k H v q E₁ hE₁) rfl
    (WeilConjectures.PoincareDuality.TraceFK.lerayThroughOpenNatIso t s b hb k H v q E₂ hE₂) rfl f
    (lerayOpenExchangeNatIso_crossNat t s b hb k H v E₁ hE₁ E₂ hE₂ f)

end WeilConjectures.Etale
end

end
