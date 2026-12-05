-- Prove2me | solution 1 for WeilConjectures.Etale.relativeChartTopLevels_succ_eq_line
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-04T06:14:30.262486+00:00
-- url     : https://prove2.me/submissions/f31af4bf-33ff-4416-8c49-66e1484f4e2a

import Mathlib
import Definitions.hex_80.hex_f8.Def_WeilConjectures_Etale_ChartLineTopLevelsHeavy
import Theorems.hex_98.hex_0d.Thm_WeilConjectures_Etale_finiteFirst_isLE_composite
import Theorems.hex_02.hex_c3.Thm_WeilConjectures_Etale_finiteFirst_isLE_first
import Theorems.hex_bc.hex_3b.Thm_WeilConjectures_Etale_finiteFirst_isLE_second
import Theorems.hex_a6.hex_d0.Thm_WeilConjectures_Etale_finiteFirst_levelDiagram
import Theorems.hex_4d.hex_8c.Thm_WeilConjectures_Etale_finiteFirst_torsion_composite
import Theorems.hex_73.hex_8f.Thm_WeilConjectures_Etale_finiteFirst_torsion_second
import Theorems.hex_19.hex_d4.Thm_WeilConjectures_Etale_lerayNativeLevelsNatIso_congr_base
import Theorems.hex_26.hex_58.Thm_WeilConjectures_Etale_lerayNativeLevelsNatIso_eq_shriekCorner
import Theorems.hex_34.hex_44.Thm_WeilConjectures_Etale_lerayShriekCorner_assoc
import Theorems.hex_18.hex_16.Thm_WeilConjectures_Etale_lerayShriekCorner_crossNat
import Theorems.hex_fb.hex_14.Thm_WeilConjectures_Etale_relativeChartTopLevels_transport

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.relativeChartTopLevels_succ_eq_line`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale WeilConjectures.ProjLine
open WeilConjectures.TraceFormula.Additivity (LocallyProjective)
open WeilConjectures.PoincareDuality WeilConjectures.PoincareDuality.TraceFK

local notation "Sp" => DerivedCategory.Plus.singleFunctor

namespace WeilConjectures.Etale

attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale

private theorem a48_abstract_nat {𝒥 𝒳 𝒴 𝒵 𝒮 : Type*} [Category* 𝒥] [Category* 𝒳] [Category* 𝒴] [Category* 𝒵]
    [Category* 𝒮] (G₀ : 𝒥 ⥤ 𝒳) (A : 𝒳 ⥤ 𝒴) (B : 𝒴 ⥤ 𝒮) (P : 𝒴 ⥤ 𝒵) (H : 𝒵 ⥤ 𝒮) {Hjp : 𝒳 ⥤ 𝒮}
    (Hi₃ : 𝒳 ⥤ 𝒵) {G₂ : 𝒥 ⥤ 𝒴} {F₄ : 𝒥 ⥤ 𝒵} {T₀ : 𝒥 ⥤ 𝒮}
    (C₁ : G₀ ⋙ Hjp ≅ G₀ ⋙ A ⋙ B) (C₂ : (G₀ ⋙ A) ⋙ B ≅ (G₀ ⋙ A) ⋙ P ⋙ H)
    (Cs : G₂ ⋙ B ≅ G₂ ⋙ P ⋙ H) (C₃ : G₀ ⋙ Hjp ≅ G₀ ⋙ Hi₃ ⋙ H) (C₄ : G₀ ⋙ Hi₃ ≅ G₀ ⋙ A ⋙ P)
    (σ : G₀ ⋙ A ⟶ G₂) (aff : G₂ ⋙ P ⟶ F₄) (T : F₄ ⋙ H ≅ T₀) (ch : G₀ ⋙ Hi₃ ⟶ F₄)
    (hn : Functor.whiskerRight σ B ≫ Cs.hom = C₂.hom ≫ Functor.whiskerRight σ (P ⋙ H))
    (hs : C₁.hom ≫ (Functor.associator _ _ _).inv ≫ C₂.hom ≫ (Functor.associator _ _ _).hom =
      C₃.hom ≫ (Functor.associator _ _ _).inv ≫ Functor.whiskerRight C₄.hom H ≫
        (Functor.associator _ _ _).hom ≫ Functor.whiskerLeft G₀ (Functor.associator _ _ _).hom)
    (hch : ch = C₄.hom ≫ (Functor.associator _ _ _).inv ≫ Functor.whiskerRight σ P ≫ aff) :
    C₁.hom ≫ (Functor.associator _ _ _).inv ≫ Functor.whiskerRight σ B ≫
        (Cs.hom ≫ (Functor.associator _ _ _).inv ≫ Functor.whiskerRight aff H ≫ T.hom) =
      C₃.hom ≫ (Functor.associator _ _ _).inv ≫ Functor.whiskerRight ch H ≫ T.hom := by
  subst hch
  ext ν
  have e1 := NatTrans.congr_app hn ν
  have e2 := NatTrans.congr_app hs ν
  simp only [NatTrans.comp_app, Functor.whiskerRight_app, Functor.associator_hom_app,
    Functor.associator_inv_app, Functor.whiskerLeft_app, Category.id_comp, Category.comp_id,
    Functor.comp_map, Functor.map_comp, Category.assoc] at e1 e2 ⊢
  rw [reassoc_of% e1, reassoc_of% e2]

set_option backward.isDefEq.respectTransparency.types false in

/-- The relative chart trace in dimension $n+1$ factors through the line trace and the trace of affine $n$-space -/
theorem _root_.solution (ℓ : ℕ) [Fact ℓ.Prime] {K : Type} [Field K] [IsAlgClosed K]
    (hℓ : (ℓ : K) ≠ 0) (A : Type) [CommRing A] [Algebra K A] [Algebra.FiniteType K A] (n : ℕ)
    {X : Scheme.{0}} (u : X ⟶ Spec (.of (MvPolynomial (Fin (n + 1)) A)))
    [Flat u] [LocallyOfFinitePresentation u] [LocallyQuasiFinite u]
    [TopologicalSpace.NoetherianSpace X]
    (a : Model u) [IsFinite a.p] (ha : LocallyProjective K a.p)
    (C : Model (Spec.map (CommRingCat.ofHom (algebraMap A (MvPolynomial (Fin (n + 1)) A))))) (hC : LocallyProjective K C.p)
    (c : Model (u ≫ Spec.map (CommRingCat.ofHom (algebraMap A (MvPolynomial (Fin (n + 1)) A))))) (hc : LocallyProjective K c.p)
    [IsFinite (a.p ≫ (relativePolynomialSuccIso A n).inv)] (ha' : LocallyProjective K (a.p ≫ (relativePolynomialSuccIso A n).inv))
    (cx : Model ((u ≫ (relativePolynomialSuccIso A n).inv) ≫ ((P1.ιU (MvPolynomial (Fin n) A)) ≫ (P1.π (MvPolynomial (Fin n) A))))) (hcx : LocallyProjective K cx.p)
    [IsLocallyNoetherian (Spec (.of A))] [LocallyOfFiniteType (c.p ≫ (Spec.map (CommRingCat.ofHom (algebraMap K A))))]
    [LocallyOfFiniteType ((relativePolynomialModel K A n).p ≫ (Spec.map (CommRingCat.ofHom (algebraMap K A))))]
    (h₃ : c.j ≫ c.p = ((cx.j ≫ cx.p) ≫ (relativePolynomialModel K A n).j) ≫ (relativePolynomialModel K A n).p)
    (hdD : ∀ s : Spec (.of A), topologicalKrullDim ↥(((relativePolynomialModel K A n).j ≫ (relativePolynomialModel K A n).p).base ⁻¹' {s}) ≤ n)
    (hS : IsUnit (ℓ : Γ(Spec (.of A), ⊤)))
    [∀ x, ((lerayShriekAb cx.j cx.p).obj ((CurveTr.Dsh ℓ X ⋙ Sp _ 0).obj x)).IsLE ((2 * 1 : ℕ) : ℤ)] :
    relativeChartTopLevels ℓ hℓ A (n + 1) u a ha C hC c hc =
      (lerayShriekCorner (Spec.map (CommRingCat.ofHom (algebraMap K A))) c.j c.p (relativePolynomialModel K A n).j (relativePolynomialModel K A n).p cx.j cx.p hc (relativePolynomialModel_locallyProjective K A n) hcx h₃ n 1 ℓ hdD hS
          (CurveTr.Dsh ℓ X) (constantLevelComplex_isLevel ℓ X)
          (fun x a => constantLevelShriek_isPrimary ℓ cx.j cx.p x a)).hom ≫
        (Functor.associator _ _ _).inv ≫
        Functor.whiskerRight (chartLineTopLevels ℓ hℓ (MvPolynomial (Fin n) A) (u ≫ (relativePolynomialSuccIso A n).inv) (⟨a.P, a.j, a.p ≫ (relativePolynomialSuccIso A n).inv, by rw [← Category.assoc, a.fac]⟩ : Model (u ≫ (relativePolynomialSuccIso A n).inv)) ha' cx hcx)
          (RfShriek.higher (relativePolynomialModel K A n).j (relativePolynomialModel K A n).p (2 * n)) ≫
        (relativeAffineSpaceTop ℓ hℓ A n (relativePolynomialModel K A n) (relativePolynomialModel_locallyProjective K A n)).hom := by
  have : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing K A
  have : IsLocallyNoetherian (Spec (.of (MvPolynomial (Fin (n + 1)) A))) := inferInstanceAs (IsLocallyNoetherian (Spec (.of (MvPolynomial (Fin (n + 1)) A))))
  have : IsLocallyNoetherian (Spec (.of (Polynomial (MvPolynomial (Fin n) A)))) := inferInstanceAs (IsLocallyNoetherian (Spec (.of (Polynomial (MvPolynomial (Fin n) A)))))
  have : IsLocallyNoetherian (Spec (.of (MvPolynomial (Fin n) A))) := inferInstanceAs (IsLocallyNoetherian (Spec (.of (MvPolynomial (Fin n) A))))
  have hw : LocallyOfFiniteType ((Spec.map (CommRingCat.ofHom (algebraMap K A)))) := by
    rw [HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)]
    exact RingHom.finiteType_algebraMap.mpr inferInstance
  have hwB : LocallyOfFiniteType ((Spec.map (CommRingCat.ofHom (algebraMap K (MvPolynomial (Fin n) A))))) := by
    rw [HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)]
    exact RingHom.finiteType_algebraMap.mpr inferInstance
  have : SmoothOfRelativeDimension (n + 1) (Spec.map (CommRingCat.ofHom (algebraMap A (MvPolynomial (Fin (n + 1)) A)))) := relativePolynomial_smooth A (n + 1)
  have hsmE : SmoothOfRelativeDimension (n + 1) (((relativePolynomialSuccIso A n).hom ≫ C.j) ≫ C.p) := by
    rw [Category.assoc, C.fac]
    simpa only [Nat.zero_add] using
      (inferInstance : SmoothOfRelativeDimension (0 + (n + 1)) ((relativePolynomialSuccIso A n).hom ≫ Spec.map (CommRingCat.ofHom (algebraMap A (MvPolynomial (Fin (n + 1)) A)))))
  have hdim (s : Spec (.of A)) :
      topologicalKrullDim ↥((((relativePolynomialSuccIso A n).hom ≫ C.j) ≫ C.p).base ⁻¹' {s}) ≤ ((n + 1 : ℕ) : WithBot ℕ∞) :=
    SmoothOfRelativeDimension.topologicalKrullDim_preimage_singleton_le _ (n + 1) s
  have hfin : LocallyQuasiFinite (a.j ≫ (a.p ≫ (relativePolynomialSuccIso A n).inv)) := by
    rw [← Category.assoc, a.fac]; infer_instance
  have hdim₀ (y : Spec (.of (Polynomial (MvPolynomial (Fin n) A)))) : topologicalKrullDim ↥((a.j ≫ (a.p ≫ (relativePolynomialSuccIso A n).inv)).base ⁻¹' {y}) ≤ 0 := by
    have hdis := (a.j ≫ (a.p ≫ (relativePolynomialSuccIso A n).inv)).isDiscrete_preimage_singleton y
    have : DiscreteTopology ↥((a.j ≫ (a.p ≫ (relativePolynomialSuccIso A n).inv)).base ⁻¹' {y}) := isDiscrete_iff_discreteTopology.mp hdis
    exact topologicalKrullDim_zero_of_discreteTopology _
  have hfac : c.j ≫ c.p = ((a.j ≫ (a.p ≫ (relativePolynomialSuccIso A n).inv)) ≫ ((relativePolynomialSuccIso A n).hom ≫ C.j)) ≫ C.p := by
    rw [c.fac]
    simp only [Category.assoc, Iso.inv_hom_id_assoc]
    rw [C.fac, ← Category.assoc, a.fac]
  have hYP : IsUnit (ℓ : Γ(Spec (.of (Polynomial (MvPolynomial (Fin n) A))), ⊤)) :=
    isUnit_natCast (Spec.map (CommRingCat.ofHom (algebraMap (MvPolynomial (Fin n) A) (Polynomial (MvPolynomial (Fin n) A)))) ≫ (Spec.map (CommRingCat.ofHom (algebraMap K (MvPolynomial (Fin n) A))))) ℓ hℓ
  have hTR := relativeChartTopLevels_transport ℓ hℓ A (n + 1) u a ha C hC c hc (relativePolynomialSuccIso A n) ha' hfac hdim hdim₀ hYP hS
  rw [hTR]
  have hstep : ((relativePolynomialSuccIso A n).hom ≫ C.j) ≫ C.p = (((P1.ιU (MvPolynomial (Fin n) A)) ≫ (P1.π (MvPolynomial (Fin n) A))) ≫ (relativePolynomialModel K A n).j) ≫ (relativePolynomialModel K A n).p := by
    rw [Category.assoc, C.fac, Category.assoc, Category.assoc, (relativePolynomialModel K A n).fac]
    exact relativePolynomialSuccIso_over A n
  have : SmoothOfRelativeDimension n ((relativePolynomialModel K A n).j ≫ (relativePolynomialModel K A n).p) := (relativePolynomialModel K A n).fac.symm ▸ relativePolynomial_smooth A n
  have hr : LocallyProjective K ((P1.π (MvPolynomial (Fin n) A))) := by
    simpa only [Iso.refl_hom, Category.comp_id] using
      WeilConjectures.TraceFormula.Glue.locallyProjective_P1_π_comp K (MvPolynomial (Fin n) A) (Iso.refl (Spec (.of (MvPolynomial (Fin n) A))))
  have : SmoothOfRelativeDimension 1 ((P1.ιU (MvPolynomial (Fin n) A)) ≫ (P1.π (MvPolynomial (Fin n) A))) := by
    simpa only [Nat.zero_add] using (inferInstance : SmoothOfRelativeDimension (0 + 1) ((P1.ιU (MvPolynomial (Fin n) A)) ≫ (P1.π (MvPolynomial (Fin n) A))))
  have hdP (s : Spec (.of (MvPolynomial (Fin n) A))) : topologicalKrullDim ↥(((P1.ιU (MvPolynomial (Fin n) A)) ≫ (P1.π (MvPolynomial (Fin n) A))).base ⁻¹' {s}) ≤ ((1 : ℕ) : WithBot ℕ∞) :=
    SmoothOfRelativeDimension.topologicalKrullDim_preimage_singleton_le _ 1 s
  have hYB : IsUnit (ℓ : Γ(Spec (.of (MvPolynomial (Fin n) A)), ⊤)) := isUnit_natCast (Spec.map (CommRingCat.ofHom (algebraMap K (MvPolynomial (Fin n) A)))) ℓ hℓ
  have hTop : (higherShriekConstSourceIso ℓ (relativePolynomialSuccIso A n) C.j C.p (2 * (n + 1)) ≪≫
      relativeAffineSpaceTop ℓ hℓ A (n + 1) C hC).hom =
      (lerayNativeLevelsNatIso (Spec.map (CommRingCat.ofHom (algebraMap K A))) ((relativePolynomialSuccIso A n).hom ≫ C.j) C.p (relativePolynomialModel K A n).j (relativePolynomialModel K A n).p (P1.ιU (MvPolynomial (Fin n) A)) (P1.π (MvPolynomial (Fin n) A)) hC (relativePolynomialModel_locallyProjective K A n) hr hstep n 1 ℓ
          hdD hdP hYB hS).hom ≫ (Functor.associator _ _ _).inv ≫
        Functor.whiskerRight (affineLineTop ℓ hℓ (MvPolynomial (Fin n) A)).hom (RfShriek.higher (relativePolynomialModel K A n).j (relativePolynomialModel K A n).p (2 * n)) ≫
        (relativeAffineSpaceTop ℓ hℓ A n (relativePolynomialModel K A n) (relativePolynomialModel_locallyProjective K A n)).hom := by
    as_aux_lemma =>
    have hu : relativeAffineSpaceTop ℓ hℓ A (n + 1) C hC =
        (higherShriekConstSourceIso ℓ (relativePolynomialSuccIso A n) C.j C.p (2 * (n + 1))).symm ≪≫
          (lerayNativeLevelsNatIso (Spec.map (CommRingCat.ofHom (algebraMap K A))) ((relativePolynomialSuccIso A n).hom ≫ C.j) C.p (relativePolynomialModel K A n).j (relativePolynomialModel K A n).p (P1.ιU (MvPolynomial (Fin n) A)) (P1.π (MvPolynomial (Fin n) A)) hC (relativePolynomialModel_locallyProjective K A n) hr hstep n 1 ℓ
            hdD hdP hYB hS ≪≫ (Functor.associator _ _ _).symm ≪≫
            Functor.isoWhiskerRight (affineLineTop ℓ hℓ (MvPolynomial (Fin n) A)) (RfShriek.higher (relativePolynomialModel K A n).j (relativePolynomialModel K A n).p (2 * n))) ≪≫
          relativeAffineSpaceTop ℓ hℓ A n (relativePolynomialModel K A n) (relativePolynomialModel_locallyProjective K A n) := rfl
    rw [hu]
    simp only [Iso.trans_hom, Iso.symm_hom, Iso.hom_inv_id_assoc, Functor.isoWhiskerRight_hom,
      Iso.symm_hom, Category.assoc]
  rw [hTop]
  have h₄ : cx.j ≫ cx.p = ((a.j ≫ (a.p ≫ (relativePolynomialSuccIso A n).inv)) ≫ (P1.ιU (MvPolynomial (Fin n) A))) ≫ (P1.π (MvPolynomial (Fin n) A)) := by
    rw [cx.fac]; simp only [Category.assoc]; rw [← Category.assoc a.j a.p, a.fac]
  have i1 : ∀ x, ((lerayShriekAb a.j (a.p ≫ (relativePolynomialSuccIso A n).inv)).obj ((CurveTr.Dsh ℓ X ⋙ Sp _ 0).obj x)).IsLE
      ((2 * 0 : ℕ) : ℤ) := finiteFirst_isLE_first ℓ a.j (a.p ≫ (relativePolynomialSuccIso A n).inv)
  have i2 : ∀ x, ((lerayShriekAb (P1.ιU (MvPolynomial (Fin n) A)) (P1.π (MvPolynomial (Fin n) A))).obj (((CurveTr.Dsh ℓ X ⋙
      RfShriek.higher a.j (a.p ≫ (relativePolynomialSuccIso A n).inv) (2 * 0)) ⋙ Sp _ 0).obj x)).IsLE ((2 * 1 : ℕ) : ℤ) :=
    finiteFirst_isLE_second ℓ a.j (a.p ≫ (relativePolynomialSuccIso A n).inv) (P1.ιU (MvPolynomial (Fin n) A)) (P1.π (MvPolynomial (Fin n) A)) hr 1 hdP hYB
  have i4 : ∀ x, ((lerayShriekAb (P1.ιU (MvPolynomial (Fin n) A)) (P1.π (MvPolynomial (Fin n) A))).obj ((lerayShriekAb a.j (a.p ≫ (relativePolynomialSuccIso A n).inv)).obj
      ((CurveTr.Dsh ℓ X ⋙ Sp _ 0).obj x))).IsLE ((2 * 1 : ℕ) : ℤ) :=
    finiteFirst_isLE_composite ℓ a.j (a.p ≫ (relativePolynomialSuccIso A n).inv) (P1.ιU (MvPolynomial (Fin n) A)) (P1.π (MvPolynomial (Fin n) A)) hr 1 hdP hYB
  have hBs : ∀ x, ((lerayShriekAb (P1.ιU (MvPolynomial (Fin n) A)) (P1.π (MvPolynomial (Fin n) A))).obj ((CurveTr.Dsh ℓ (Spec (.of (Polynomial (MvPolynomial (Fin n) A)))) ⋙ Sp _ 0).obj x)).IsLE
      ((2 * 1 : ℕ) : ℤ) := fun x => by
    have h := constantLevelShriek_isLE (P1.ιU (MvPolynomial (Fin n) A)) (P1.π (MvPolynomial (Fin n) A)) hr 1 ℓ hdP hYB x
    push_cast at h ⊢
    exact h
  have hE1 := lerayNativeLevelsNatIso_eq_shriekCorner (Spec.map (CommRingCat.ofHom (algebraMap K A))) c.j c.p ((relativePolynomialSuccIso A n).hom ≫ C.j) C.p a.j (a.p ≫ (relativePolynomialSuccIso A n).inv)
    hc hC ha' hfac (n + 1) 0 ℓ hdim hdim₀ hYP hS
  have hEs := lerayNativeLevelsNatIso_eq_shriekCorner (Spec.map (CommRingCat.ofHom (algebraMap K A))) ((relativePolynomialSuccIso A n).hom ≫ C.j) C.p (relativePolynomialModel K A n).j (relativePolynomialModel K A n).p (P1.ιU (MvPolynomial (Fin n) A)) (P1.π (MvPolynomial (Fin n) A))
    hC (relativePolynomialModel_locallyProjective K A n) hr hstep n 1 ℓ hdD hdP hYB hS
  rw [hE1, hEs]
  have hwB' : (Spec.map (CommRingCat.ofHom (algebraMap K (MvPolynomial (Fin n) A)))) = (relativePolynomialModel K A n).j ≫ (relativePolynomialModel K A n).p ≫ (Spec.map (CommRingCat.ofHom (algebraMap K A))) := by
    rw [← Category.assoc, (relativePolynomialModel K A n).fac, ← Spec.map_comp, ← CommRingCat.ofHom_comp, ← IsScalarTower.algebraMap_eq]
  have hch : chartLineTopLevels ℓ hℓ (MvPolynomial (Fin n) A) (u ≫ (relativePolynomialSuccIso A n).inv) (⟨a.P, a.j, a.p ≫ (relativePolynomialSuccIso A n).inv, by rw [← Category.assoc, a.fac]⟩ : Model (u ≫ (relativePolynomialSuccIso A n).inv)) ha' cx hcx =
      (lerayShriekCorner ((relativePolynomialModel K A n).j ≫ (relativePolynomialModel K A n).p ≫ (Spec.map (CommRingCat.ofHom (algebraMap K A)))) cx.j cx.p (P1.ιU (MvPolynomial (Fin n) A)) (P1.π (MvPolynomial (Fin n) A)) a.j (a.p ≫ (relativePolynomialSuccIso A n).inv) hcx hr ha' h₄ 1 0 ℓ
          hdP hYB (CurveTr.Dsh ℓ X) (constantLevelComplex_isLevel ℓ X)
          (fun x a' => constantLevelShriek_isPrimary ℓ a.j (a.p ≫ (relativePolynomialSuccIso A n).inv) x a')).hom ≫
        (Functor.associator _ _ _).inv ≫ Functor.whiskerRight ((Functor.associator _ _ _).hom ≫
          Functor.whiskerLeft (CurveTr.Lseq ℓ) (qfTraceConst (⟨a.P, a.j, a.p ≫ (relativePolynomialSuccIso A n).inv, by rw [← Category.assoc, a.fac]⟩ : Model (u ≫ (relativePolynomialSuccIso A n).inv)))) (RfShriek.higher (P1.ιU (MvPolynomial (Fin n) A)) (P1.π (MvPolynomial (Fin n) A)) (2 * 1)) ≫
        (affineLineTop ℓ hℓ (MvPolynomial (Fin n) A)).hom := by
    as_aux_lemma =>
    rw [← lerayNativeLevelsNatIso_eq_shriekCorner ((relativePolynomialModel K A n).j ≫ (relativePolynomialModel K A n).p ≫ (Spec.map (CommRingCat.ofHom (algebraMap K A)))) cx.j cx.p (P1.ιU (MvPolynomial (Fin n) A)) (P1.π (MvPolynomial (Fin n) A)) a.j
      (a.p ≫ (relativePolynomialSuccIso A n).inv) hcx hr ha' h₄ 1 0 ℓ hdP hdim₀ hYP hYB,
      ← lerayNativeLevelsNatIso_congr_base (Spec.map (CommRingCat.ofHom (algebraMap K (MvPolynomial (Fin n) A)))) ((relativePolynomialModel K A n).j ≫ (relativePolynomialModel K A n).p ≫ (Spec.map (CommRingCat.ofHom (algebraMap K A)))) hwB' cx.j cx.p (P1.ιU (MvPolynomial (Fin n) A)) (P1.π (MvPolynomial (Fin n) A)) a.j
        (a.p ≫ (relativePolynomialSuccIso A n).inv) hcx hr ha' h₄ 1 0 ℓ hdP hdim₀ hYP hYB]
    rfl
  have hs := lerayShriekCorner_assoc (Spec.map (CommRingCat.ofHom (algebraMap K A))) c.j c.p a.j (a.p ≫ (relativePolynomialSuccIso A n).inv) ((relativePolynomialSuccIso A n).hom ≫ C.j) C.p (P1.ιU (MvPolynomial (Fin n) A)) (P1.π (MvPolynomial (Fin n) A))
    (relativePolynomialModel K A n).j (relativePolynomialModel K A n).p cx.j cx.p hc ha' hC hr (relativePolynomialModel_locallyProjective K A n) hcx hfac hstep h₃ h₄ n 1 ℓ hdim hdD hdP hS hYB
    (CurveTr.Dsh ℓ X) (constantLevelComplex_isLevel ℓ X) (finiteFirst_levelDiagram ℓ a.j (a.p ≫ (relativePolynomialSuccIso A n).inv))
    (fun x a' => constantLevelShriek_isPrimary ℓ a.j (a.p ≫ (relativePolynomialSuccIso A n).inv) x a')
    (fun x a' => finiteFirst_torsion_second ℓ (Spec.map (CommRingCat.ofHom (algebraMap K (MvPolynomial (Fin n) A)))) a.j (a.p ≫ (relativePolynomialSuccIso A n).inv) (P1.ιU (MvPolynomial (Fin n) A)) (P1.π (MvPolynomial (Fin n) A)) cx.j cx.p ha' hr hcx h₄ x a')
    (fun x a' => constantLevelShriek_isPrimary ℓ cx.j cx.p x a')
    (fun x a' => finiteFirst_torsion_composite ℓ (Spec.map (CommRingCat.ofHom (algebraMap K (MvPolynomial (Fin n) A)))) a.j (a.p ≫ (relativePolynomialSuccIso A n).inv) (P1.ιU (MvPolynomial (Fin n) A)) (P1.π (MvPolynomial (Fin n) A)) cx.j cx.p ha' hr hcx h₄ x a')
  let σ₀ := (Functor.associator _ _ _).hom ≫ Functor.whiskerLeft (CurveTr.Lseq ℓ) (qfTraceConst (⟨a.P, a.j, a.p ≫ (relativePolynomialSuccIso A n).inv, by rw [← Category.assoc, a.fac]⟩ : Model (u ≫ (relativePolynomialSuccIso A n).inv)))
  refine a48_abstract_nat (CurveTr.Dsh ℓ X) (RfShriek.higher a.j (a.p ≫ (relativePolynomialSuccIso A n).inv) (2 * 0))
    (RfShriek.higher ((relativePolynomialSuccIso A n).hom ≫ C.j) C.p (2 * (n + 1))) (RfShriek.higher (P1.ιU (MvPolynomial (Fin n) A)) (P1.π (MvPolynomial (Fin n) A)) (2 * 1))
    (RfShriek.higher (relativePolynomialModel K A n).j (relativePolynomialModel K A n).p (2 * n)) (RfShriek.higher cx.j cx.p (2 * 1)) _ _ _ _ _ σ₀ _ _ _ ?_ hs hch
  refine NatTrans.ext (funext fun ν => ?_)
  as_aux_lemma =>
  rw [NatTrans.comp_app, NatTrans.comp_app, Functor.whiskerRight_app, Functor.whiskerRight_app]
  exact lerayShriekCorner_crossNat (Spec.map (CommRingCat.ofHom (algebraMap K A))) ((relativePolynomialSuccIso A n).hom ≫ C.j) C.p (relativePolynomialModel K A n).j (relativePolynomialModel K A n).p (P1.ιU (MvPolynomial (Fin n) A)) (P1.π (MvPolynomial (Fin n) A)) hC (relativePolynomialModel_locallyProjective K A n) hr hstep
    n 1 ℓ hdD hS (CurveTr.Dsh ℓ X ⋙ RfShriek.higher a.j (a.p ≫ (relativePolynomialSuccIso A n).inv) (2 * 0))
    (finiteFirst_levelDiagram ℓ a.j (a.p ≫ (relativePolynomialSuccIso A n).inv))
    (fun x a' => finiteFirst_torsion_second ℓ (Spec.map (CommRingCat.ofHom (algebraMap K (MvPolynomial (Fin n) A)))) a.j (a.p ≫ (relativePolynomialSuccIso A n).inv) (P1.ιU (MvPolynomial (Fin n) A)) (P1.π (MvPolynomial (Fin n) A)) cx.j cx.p ha' hr hcx h₄ x a')
    (CurveTr.Dsh ℓ (Spec (.of (Polynomial (MvPolynomial (Fin n) A))))) (constantLevelComplex_isLevel ℓ (Spec (.of (Polynomial (MvPolynomial (Fin n) A)))))
    (fun x a' => constantLevelShriek_isPrimary ℓ (P1.ιU (MvPolynomial (Fin n) A)) (P1.π (MvPolynomial (Fin n) A)) x a') (σ₀.app ν)
end WeilConjectures.Etale
end

end
