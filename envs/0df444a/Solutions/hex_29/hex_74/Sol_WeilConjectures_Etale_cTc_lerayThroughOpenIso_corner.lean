-- Prove2me | solution 1 for WeilConjectures.Etale.cTc.lerayThroughOpenIso_corner
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T18:11:02.083011+00:00
-- url     : https://prove2.me/submissions/d9cc7023-7c66-4e2a-b5a0-a51e331d2426

import Mathlib
import Definitions.hex_79.hex_1e.Def_WeilConjectures_Etale_cTc_LerayThroughOpenIsoCornerDefs
import Theorems.hex_f1.hex_b5.Thm_WeilConjectures_Etale_L2c_lerayOpenExchangeNatIso_cocycle_inner
import Theorems.hex_62.hex_12.Thm_WeilConjectures_Etale_lerayDominatedNatIso_hom_app
import Theorems.hex_3e.hex_4c.Thm_WeilConjectures_Etale_lerayDominatedNatIso_id
import Theorems.hex_c3.hex_f2.Thm_WeilConjectures_Etale_lerayThroughOpenIso_hom_app

attribute [local instance] WeilConjectures.Etale.cTc.cTcShriekLimits

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.cTc.lerayThroughOpenIso_corner`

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
open WeilConjectures.TraceFormula.Additivity (LocallyProjective pullPlus)
open WeilConjectures.TraceFormula.Proj (derivedPush)
open WeilConjectures.PoincareDuality.TraceFK (lerayShriekAb lerayOpenExchangeNatIso LerayLevelDiagram derivedPushCompositionNatIso lerayDominatedNatIso)

namespace WeilConjectures.Etale.cTc

attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale

private lemma exch_congr {K : Type} [Field K] [PerfectField K] {X T P Q Y : Scheme.{0}}
    (t : T ⟶ P) [IsOpenImmersion t] (s₁ s₂ : T ⟶ Y) (b₁ b₂ : P ⟶ Q) [IsProper b₁] [IsProper b₂]
    (hb₁ : LocallyProjective K b₁) (hb₂ : LocallyProjective K b₂) (k : Y ⟶ Q) [IsOpenImmersion k]
    (H₁ : IsPullback t s₁ b₁ k) (H₂ : IsPullback t s₂ b₂ k) (es : s₁ = s₂) (eb : b₁ = b₂)
    (v : X ⟶ T) [IsOpenImmersion v] {D : Type*} [Category* D]
    (E : D ⥤ DerivedCategory.Plus (SmallEtaleAbelianSheaf X)) (hE : LerayLevelDiagram E) (x : D) :
    (lerayOpenExchangeNatIso t s₁ b₁ hb₁ k H₁ v E hE).inv.app x =
      eqToHom (by subst es eb; rfl) ≫ (lerayOpenExchangeNatIso t s₂ b₂ hb₂ k H₂ v E hE).inv.app x ≫
        eqToHom (by subst es eb; rfl) := by
  subst es eb
  simp

private lemma dPC_eqToHom {P Q S : Scheme.{0}} (b : P ⟶ Q) (q : Q ⟶ S)
    {A A' : DerivedCategory.Plus (SmallEtaleAbelianSheaf P)} (e : A' = A)
    (h : (derivedPush q).obj ((derivedPush b).obj A') = (derivedPush q).obj ((derivedPush b).obj A))
    (h' : (derivedPush (b ≫ q)).obj A' = (derivedPush (b ≫ q)).obj A) :
    (derivedPushCompositionNatIso b q).hom.app A' ≫ eqToHom h =
      eqToHom h' ≫ (derivedPushCompositionNatIso b q).hom.app A := by
  subst e
  simp

private lemma shriek_obj_congr {X Z : Scheme.{0}} {h h' : X ⟶ Z} [IsOpenImmersion h] [IsOpenImmersion h']
    (e : h = h') (M : DerivedCategory.Plus (SmallEtaleAbelianSheaf X)) :
    (pullPlus (shriek h)).obj M = (pullPlus (shriek h')).obj M := by
  subst e; rfl

private lemma dom_id_gen {K : Type} [Field K] [PerfectField K] {X T S : Scheme.{0}}
    (j u : X ⟶ T) [IsOpenImmersion j] [IsOpenImmersion u] (e : u = j) (p : T ⟶ S)
    (h1 : LocallyProjective K (𝟙 T)) (H : IsPullback u (𝟙 X) (𝟙 T) j) {D : Type*} [Category* D]
    (E : D ⥤ DerivedCategory.Plus (SmallEtaleAbelianSheaf X)) (hE : LerayLevelDiagram E) (x : D) :
    (lerayDominatedNatIso j p (𝟙 T) h1 u H E hE).hom.app x = eqToHom (by subst e; simp) := by
  subst e
  rw [lerayDominatedNatIso_id]
  simp

/-- Change of corner for the passage through an open subset -/
theorem _root_.solution {K : Type} [Field K] [PerfectField K]
    {X T T' P Q Y S : Scheme.{0}} (t : T ⟶ P) [IsOpenImmersion t] (s : T ⟶ Y)
    (t' : T' ⟶ P) [IsOpenImmersion t'] (s' : T' ⟶ Y) (b : P ⟶ Q) [IsProper b]
    (hb : LocallyProjective K b) (k : Y ⟶ Q) [IsOpenImmersion k]
    (H : IsPullback t s b k) (H' : IsPullback t' s' b k)
    (φ : T' ⟶ T) [IsIso φ] [IsProper φ] (hφ : LocallyProjective K φ) (h1 : LocallyProjective K (𝟙 P))
    (hφt : φ ≫ t = t') (hφs : φ ≫ s = s')
    (v : X ⟶ T) [IsOpenImmersion v] (v' : X ⟶ T') [IsOpenImmersion v'] (hv : v' ≫ φ = v)
    (Hv : IsPullback v' (𝟙 X) φ v) (q : Q ⟶ S) {D : Type*} [Category* D]
    (E : D ⥤ DerivedCategory.Plus (SmallEtaleAbelianSheaf X)) (hE : LerayLevelDiagram E) (x : D) :
    (lerayThroughOpenIso t' s' b hb k H' v' q E hE).hom.app x =
      eqToHom (by rw [lerayShriekAb_congr' (show v' ≫ t' = v ≫ t by rw [← hφt, ← Category.assoc, hv])]) ≫
        (lerayThroughOpenIso t s b hb k H v q E hE).hom.app x ≫
        (lerayShriekAb k q).map ((lerayDominatedNatIso v s φ hφ v' Hv E hE).inv.app x) ≫
        eqToHom (by rw [hφs]; rfl) := by
  have hvt : v' ≫ t' = v ≫ t := by rw [← hφt, ← Category.assoc, hv]
  have Ht : IsPullback t' φ (𝟙 P) t := IsPullback.of_vert_isIso ⟨by rw [Category.comp_id, hφt]⟩
  have Hvt : IsPullback (v' ≫ t') (𝟙 X) (𝟙 P) (v ≫ t) :=
    IsPullback.of_vert_isIso ⟨by rw [Category.comp_id, Category.id_comp, hvt]⟩
  have Hc : IsPullback t' (φ ≫ s) (𝟙 P ≫ b) k := by rw [hφs, Category.id_comp]; exact H'
  have h1b : LocallyProjective K (𝟙 P ≫ b) := by rw [Category.id_comp]; exact hb
  have c2 := L2c.lerayOpenExchangeNatIso_cocycle_inner v t s b hb k H (𝟙 P) h1 φ hφ t' v' Ht Hv Hvt Hc h1b E hE x
  have ec := exch_congr t' s' (φ ≫ s) b (𝟙 P ≫ b) hb h1b k H' Hc hφs.symm (Category.id_comp b).symm v' E hE x
  have dh := lerayDominatedNatIso_hom_app (v ≫ t) b (𝟙 P) h1 (v' ≫ t') Hvt E hE x
  have di := dom_id_gen (v ≫ t) (v' ≫ t') hvt b h1 Hvt E hE x
  have dφ := lerayDominatedNatIso_hom_app v s φ hφ v' Hv E hE x
  have dφi : (lerayDominatedNatIso v s φ hφ v' Hv E hE).inv.app x =
      (derivedPush s).map ((dominatedInnerIso v φ hφ v' Hv E hE).inv.app x) ≫
        (derivedPushCompositionNatIso φ s).inv.app ((pullPlus (shriek v')).obj (E.obj x)) := by
    rw [← cancel_epi ((lerayDominatedNatIso v s φ hφ v' Hv E hE).hom.app x), Iso.hom_inv_id_app, dφ]
    simp only [Category.assoc]
    erw [← Functor.map_comp_assoc (derivedPush s), Iso.hom_inv_id_app, CategoryTheory.Functor.map_id,
      Category.id_comp, Iso.hom_inv_id_app]
    rfl
  rw [lerayThroughOpenIso_hom_app, lerayThroughOpenIso_hom_app, ec, c2, ← reassoc_of% dh, di, dφi]
  simp only [Functor.map_comp, eqToHom_map, Category.assoc, eqToHom_trans_assoc]
  rw [← Category.assoc, dPC_eqToHom b q (shriek_obj_congr hvt (E.obj x))]
  simp only [Category.assoc]
  rfl

end WeilConjectures.Etale.cTc
end

end
