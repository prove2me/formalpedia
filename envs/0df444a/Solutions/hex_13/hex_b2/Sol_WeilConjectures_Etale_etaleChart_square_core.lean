-- Prove2me | solution 1 for WeilConjectures.Etale.etaleChart_square_core
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-04T09:47:40.79756+00:00
-- url     : https://prove2.me/submissions/345f28b4-8fbb-433a-8618-02cf3e818144

import Mathlib
import Theorems.hex_a6.hex_d0.Thm_WeilConjectures_Etale_finiteFirst_levelDiagram
import Theorems.hex_4d.hex_8c.Thm_WeilConjectures_Etale_finiteFirst_torsion_composite
import Theorems.hex_73.hex_8f.Thm_WeilConjectures_Etale_finiteFirst_torsion_second
import Theorems.hex_34.hex_44.Thm_WeilConjectures_Etale_lerayShriekCorner_assoc
import Theorems.hex_18.hex_16.Thm_WeilConjectures_Etale_lerayShriekCorner_crossNat
import Theorems.hex_aa.hex_c3.Thm_WeilConjectures_Etale_lerayShriekCorner_innerIdentity_qfTrace
import Theorems.hex_76.hex_1e.Thm_WeilConjectures_Etale_lerayShriekCorner_outerIdentity_qfTrace

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.etaleChart_square_core`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale
open WeilConjectures.TraceFormula.Additivity (LocallyProjective)
open WeilConjectures.PoincareDuality WeilConjectures.PoincareDuality.TraceFK

local notation "Hp" => DerivedCategory.Plus.homologyFunctor
local notation "Sp" => DerivedCategory.Plus.singleFunctor

namespace WeilConjectures.Etale

attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale

private theorem pc_corner_degree {K : Type} [Field K] [PerfectField K] {X Y S P Q M : Scheme.{0}}
    (w : S ⟶ Spec (.of K))
    (j : X ⟶ P) [IsOpenImmersion j] (p : P ⟶ S) [IsProper p]
    (k : Y ⟶ Q) [IsOpenImmersion k] (q : Q ⟶ S) [IsProper q]
    (i : X ⟶ M) [IsOpenImmersion i] (r : M ⟶ Y) [IsProper r]
    [LocallyOfFiniteType (p ≫ w)] [LocallyOfFiniteType (q ≫ w)]
    [TopologicalSpace.NoetherianSpace X] [IsLocallyNoetherian S]
    (hp : LocallyProjective K p) (hq : LocallyProjective K q) (hr : LocallyProjective K r)
    (h : j ≫ p = ((i ≫ r) ≫ k) ≫ q) {n n' : ℕ} (hn : n = n') (e ℓ : ℕ)
    (hd : ∀ s : S, topologicalKrullDim ↥((k ≫ q).base ⁻¹' {s}) ≤ n)
    (hd' : ∀ s : S, topologicalKrullDim ↥((k ≫ q).base ⁻¹' {s}) ≤ n') (hS : IsUnit (ℓ : Γ(S, ⊤)))
    {D : Type*} [Category* D] (G : D ⥤ SmallEtaleAbelianSheaf X)
    (hG : LerayLevelDiagram (G ⋙ Sp (SmallEtaleAbelianSheaf X) 0))
    [∀ x, ((lerayShriekAb i r).obj ((G ⋙ Sp _ 0).obj x)).IsLE ((2 * e : ℕ) : ℤ)]
    (ht : ∀ (x : D) (a : ℤ), ∃ N : ℕ, (ℓ ^ N) • 𝟙 ((Hp _ a).obj
      ((lerayShriekAb i r).obj ((G ⋙ Sp _ 0).obj x))) = 0) (x : D) :
    (lerayShriekCorner w j p k q i r hp hq hr h n' e ℓ hd' hS G hG ht).hom.app x =
      eqToHom (by subst hn; rfl) ≫ (lerayShriekCorner w j p k q i r hp hq hr h n e ℓ hd hS G hG ht).hom.app x ≫
        eqToHom (by subst hn; rfl) := by
  subst hn
  simp

private theorem pc_degree_nat {X P Y : Scheme.{0}} (i : X ⟶ P) [IsOpenImmersion i] (r : P ⟶ Y)
    {n n' : ℕ} (hn : n = n') {A B : SmallEtaleAbelianSheaf X} (f : A ⟶ B) :
    eqToHom (by subst hn; rfl :
        (RfShriek.higher i r (2 * n)).obj A = (RfShriek.higher i r (2 * n')).obj A) ≫
      (RfShriek.higher i r (2 * n')).map f =
    (RfShriek.higher i r (2 * n)).map f ≫ eqToHom (by subst hn; rfl) := by
  subst hn
  simp

private theorem pc_reassoc {𝒞 : Type*} [Category* 𝒞] {a b c d : 𝒞} {f : a ⟶ b} {g : b ⟶ d} {f' : a ⟶ c}
    {g' : c ⟶ d} (h : f ≫ g = f' ≫ g') {e : 𝒞} (k : d ⟶ e) : f ≫ g ≫ k = f' ≫ g' ≫ k := by
  rw [← Category.assoc, h, Category.assoc]

private theorem pc_corner_assoc_app {D 𝒜 ℬ 𝒞 ℰ : Type*} [Category* D] [Category* 𝒜] [Category* ℬ]
    [Category* 𝒞] [Category* ℰ] (G : D ⥤ 𝒜) (R1 : 𝒜 ⥤ ℬ) (Rc : ℬ ⥤ ℰ) (Ra : ℬ ⥤ 𝒞) (RC : 𝒞 ⥤ ℰ)
    (RW : 𝒜 ⥤ ℰ) (RaW : 𝒜 ⥤ 𝒞) (E1 : G ⋙ RW ≅ G ⋙ R1 ⋙ Rc) (EG : (G ⋙ R1) ⋙ Rc ≅ (G ⋙ R1) ⋙ Ra ⋙ RC)
    (EW : G ⋙ RW ≅ G ⋙ RaW ⋙ RC) (cA : G ⋙ RaW ≅ G ⋙ R1 ⋙ Ra)
    (h : E1.hom ≫ (Functor.associator G R1 Rc).inv ≫ EG.hom ≫ (Functor.associator G R1 (Ra ⋙ RC)).hom =
      EW.hom ≫ (Functor.associator G RaW RC).inv ≫ Functor.whiskerRight cA.hom RC ≫
        (Functor.associator G (R1 ⋙ Ra) RC).hom ≫ Functor.whiskerLeft G (Functor.associator R1 Ra RC).hom)
    (x : D) :
    E1.hom.app x ≫ EG.hom.app x = EW.hom.app x ≫ RC.map (cA.hom.app x) := by
  have := congrArg (fun t => t.app x) h
  simpa using this

set_option maxHeartbeats 800000 in
set_option backward.isDefEq.respectTransparency.types false in

/-- Core of the chase for the square (2.9.3) with the same model on both sides -/
theorem _root_.solution {K : Type} [Field K] [PerfectField K] (ℓ : ℕ) [Fact ℓ.Prime]
    {X S P Q : Scheme.{0}} (w : S ⟶ Spec (.of K))
    (j : X ⟶ P) [IsOpenImmersion j] (p : P ⟶ S) [IsProper p]
    (k : X ⟶ Q) [IsOpenImmersion k] (q : Q ⟶ S) [IsProper q]
    {u' : X ⟶ X} [Flat u'] [LocallyOfFinitePresentation u'] (hu' : u' = 𝟙 X) (m' : Model u') [IsFinite m'.p]
    {u : S ⟶ S} [Flat u] [LocallyOfFinitePresentation u] (hu : u = 𝟙 S) (m : Model u) [IsFinite m.p]
    [LocallyOfFiniteType (p ≫ w)] [LocallyOfFiniteType (q ≫ w)] [LocallyOfFiniteType (m.p ≫ w)]
    [TopologicalSpace.NoetherianSpace X] [TopologicalSpace.NoetherianSpace S] [IsLocallyNoetherian S]
    (hp : LocallyProjective K p) (hq : LocallyProjective K q) (hm' : LocallyProjective K m'.p)
    (hm : LocallyProjective K m.p)
    (h₁ : j ≫ p = ((m'.j ≫ m'.p) ≫ k) ≫ q) (h₂ : k ≫ q = ((k ≫ q) ≫ m.j) ≫ m.p)
    (h₃ : j ≫ p = ((k ≫ q) ≫ m.j) ≫ m.p) (h₄ : k ≫ q = ((m'.j ≫ m'.p) ≫ k) ≫ q) (e : ℕ)
    (hdC : ∀ s : S, topologicalKrullDim ↥((k ≫ q).base ⁻¹' {s}) ≤ e)
    (hdC0 : ∀ s : S, topologicalKrullDim ↥((k ≫ q).base ⁻¹' {s}) ≤ (0 + e : ℕ))
    (hdm : ∀ s : S, topologicalKrullDim ↥((m.j ≫ m.p).base ⁻¹' {s}) ≤ (0 : ℕ))
    (hS : IsUnit (ℓ : Γ(S, ⊤)))
    [∀ x, ((lerayShriekAb m'.j m'.p).obj ((CurveTr.Dsh ℓ X ⋙ Sp _ 0).obj x)).IsLE ((2 * 0 : ℕ) : ℤ)]
    [∀ x, ((lerayShriekAb k q).obj ((CurveTr.Dsh ℓ X ⋙ Sp _ 0).obj x)).IsLE ((2 * e : ℕ) : ℤ)]
    [∀ x, ((lerayShriekAb k q).obj (((CurveTr.Dsh ℓ X ⋙ RfShriek.higher m'.j m'.p (2 * 0)) ⋙
        Sp _ 0).obj x)).IsLE ((2 * e : ℕ) : ℤ)]
    [∀ x, ((lerayShriekAb k q).obj ((lerayShriekAb m'.j m'.p).obj
      ((CurveTr.Dsh ℓ X ⋙ Sp _ 0).obj x))).IsLE ((2 * e : ℕ) : ℤ)]
    (ν : ℕ) (φ : (RfShriek.higher k q (2 * e)).obj ((CurveTr.Dsh ℓ X).obj ν) ⟶ (CurveTr.Dsh ℓ S).obj ν) :
    (lerayShriekCorner w j p k q m'.j m'.p hp hq hm' h₁ e 0 ℓ hdC hS (CurveTr.Dsh ℓ X)
        (constantLevelComplex_isLevel ℓ X) (fun x b => constantLevelShriek_isPrimary ℓ m'.j m'.p x b)).hom.app ν ≫
      (Functor.associator (CurveTr.Dsh ℓ X) (RfShriek.higher m'.j m'.p (2 * 0))
        (RfShriek.higher k q (2 * e))).inv.app ν ≫
      (RfShriek.higher k q (2 * e)).map
        (((Functor.associator _ _ _).hom ≫ Functor.whiskerLeft (CurveTr.Lseq ℓ) (qfTraceConst m') :
          CurveTr.Dsh ℓ X ⋙ higher m' 0 ⟶ CurveTr.Dsh ℓ X).app ν) ≫ φ =
    eqToHom (by rw [Nat.zero_add]; rfl) ≫
      (lerayShriekCorner w j p m.j m.p k q hp hm hq h₃ 0 e ℓ hdm hS (CurveTr.Dsh ℓ X)
        (constantLevelComplex_isLevel ℓ X) (fun x b => constantLevelShriek_isPrimary ℓ k q x b)).hom.app ν ≫
      (Functor.associator (CurveTr.Dsh ℓ X) (RfShriek.higher k q (2 * e))
        (RfShriek.higher m.j m.p (2 * 0))).inv.app ν ≫
      (higher m 0).map φ ≫
      (((Functor.associator _ _ _).hom ≫ Functor.whiskerLeft (CurveTr.Lseq ℓ) (qfTraceConst m) :
          CurveTr.Dsh ℓ S ⋙ higher m 0 ⟶ CurveTr.Dsh ℓ S).app ν) := by

  suffices hold : (lerayShriekCorner w j p k q m'.j m'.p hp hq hm' h₁ e 0 ℓ hdC hS (CurveTr.Dsh ℓ X)
        (constantLevelComplex_isLevel ℓ X) (fun x b => constantLevelShriek_isPrimary ℓ m'.j m'.p x b)).hom.app ν ≫
      (RfShriek.higher k q (2 * e)).map ((qfTraceConst m').app ((CurveTr.Lseq ℓ).obj ν) :
        (RfShriek.higher m'.j m'.p (2 * 0)).obj ((CurveTr.Dsh ℓ X).obj ν) ⟶ _) ≫ φ =
    eqToHom (by rw [Nat.zero_add]; rfl) ≫
      (lerayShriekCorner w j p m.j m.p k q hp hm hq h₃ 0 e ℓ hdm hS (CurveTr.Dsh ℓ X)
        (constantLevelComplex_isLevel ℓ X) (fun x b => constantLevelShriek_isPrimary ℓ k q x b)).hom.app ν ≫
      (RfShriek.higher m.j m.p (2 * 0)).map φ ≫
      ((qfTraceConst m).app ((CurveTr.Lseq ℓ).obj ν) :
        (RfShriek.higher m.j m.p (2 * 0)).obj ((CurveTr.Dsh ℓ S).obj ν) ⟶ _) by
    simp only [Functor.associator_inv_app, Category.id_comp]; exact hold
  have hs1 := pc_corner_assoc_app (CurveTr.Dsh ℓ X) (RfShriek.higher m'.j m'.p (2 * 0))
    (RfShriek.higher k q (2 * (0 + e))) (RfShriek.higher k q (2 * e)) (RfShriek.higher m.j m.p (2 * 0))
    (RfShriek.higher j p (2 * (0 + e))) (RfShriek.higher k q (2 * e)) _ _ _ _
    (lerayShriekCorner_assoc w j p m'.j m'.p k q k q m.j m.p k q hp hm' hq hq hm hq
      h₁ h₂ h₃ h₄ 0 e ℓ hdC0 hdm hdC hS hS (CurveTr.Dsh ℓ X)
      (constantLevelComplex_isLevel ℓ _) (finiteFirst_levelDiagram ℓ m'.j m'.p)
      (fun x b => constantLevelShriek_isPrimary ℓ m'.j m'.p x b)
      (fun x b => finiteFirst_torsion_second ℓ w m'.j m'.p k q k q hm' hq hq h₄ x b)
      (fun x b => constantLevelShriek_isPrimary ℓ k q x b)
      (fun x b => finiteFirst_torsion_composite ℓ w m'.j m'.p k q k q hm' hq hq h₄ x b)) ν
  have hP1 := lerayShriekCorner_innerIdentity_qfTrace ℓ (m.j ≫ m.p ≫ w) k q hu' m' hq hm' h₄ e hdC hS ν
  have hP2 := lerayShriekCorner_outerIdentity_qfTrace ℓ w k q hu m hq hm h₂ e hdm hS ν
    ((CurveTr.Lseq ℓ).obj ν) φ
  have hDL := pc_corner_degree w j p k q m'.j m'.p hp hq hm' h₁ (Nat.zero_add e) 0 ℓ hdC0 hdC hS
    (CurveTr.Dsh ℓ X) (constantLevelComplex_isLevel ℓ _)
    (fun x b => constantLevelShriek_isPrimary ℓ m'.j m'.p x b) ν
  have hcross := lerayShriekCorner_crossNat w k q m.j m.p k q hq hm hq h₂ 0 e ℓ hdm hS
    (CurveTr.Dsh ℓ X ⋙ RfShriek.higher m'.j m'.p (2 * 0)) (finiteFirst_levelDiagram ℓ m'.j m'.p)
    (fun x b => finiteFirst_torsion_second ℓ w m'.j m'.p k q k q hm' hq hq h₄ x b)
    (CurveTr.Dsh ℓ X) (constantLevelComplex_isLevel ℓ _)
    (fun x b => constantLevelShriek_isPrimary ℓ k q x b) (x₁ := ν) (x₂ := ν)
    ((qfTraceConst m').app ((CurveTr.Lseq ℓ).obj ν) :
      (RfShriek.higher m'.j m'.p (2 * 0)).obj ((CurveTr.Dsh ℓ X).obj ν) ⟶ _)
  have hnat := pc_degree_nat k q (Nat.zero_add e) ((qfTraceConst m').app ((CurveTr.Lseq ℓ).obj ν) :
      (RfShriek.higher m'.j m'.p (2 * 0)).obj ((CurveTr.Dsh ℓ X).obj ν) ⟶ _)
  rw [hDL]
  simp only [Category.assoc]
  rw [pc_reassoc hnat, ← hP2, pc_reassoc hcross, pc_reassoc hs1, ← Functor.map_comp_assoc, hP1]
  erw [CategoryTheory.Functor.map_id, Category.id_comp]

end WeilConjectures.Etale
end

end
