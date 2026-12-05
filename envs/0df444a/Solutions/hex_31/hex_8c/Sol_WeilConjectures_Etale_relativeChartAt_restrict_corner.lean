-- Prove2me | solution 1 for WeilConjectures.Etale.relativeChartAt_restrict_corner
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-05T06:42:47.3813+00:00
-- url     : https://prove2.me/submissions/c6851639-97ab-4b61-ba98-6a2ac15becb1

import Mathlib
import Definitions.hex_56.hex_f5.Def_WeilConjectures_Etale_RelativeChartAtHeavy
import Theorems.hex_02.hex_c3.Thm_WeilConjectures_Etale_finiteFirst_isLE_first
import Theorems.hex_26.hex_58.Thm_WeilConjectures_Etale_lerayNativeLevelsNatIso_eq_shriekCorner
import Theorems.hex_96.hex_4d.Thm_WeilConjectures_Etale_chartOpen_cornerIdentity_models_corner
import Theorems.hex_82.hex_69.Thm_WeilConjectures_Etale_varThree_degreeZero_restrict_open_corner

set_option maxHeartbeats 400000

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.relativeChartAt_restrict_corner`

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

set_option backward.isDefEq.respectTransparency.types false in

private theorem lerayShriekCorner_open_qfTraceConst_model {K : Type} [Field K] [PerfectField K] (ℓ : ℕ) [Fact ℓ.Prime]
    {W X T : Scheme.{0}} (w : T ⟶ Spec (.of K)) (ι : W ⟶ X) [IsOpenImmersion ι]
    {u : X ⟶ T} [Flat u] [LocallyOfFinitePresentation u] (a : Model u) [IsFinite a.p]
    {uW : W ⟶ T} [Flat uW] [LocallyOfFinitePresentation uW] (huW : ι ≫ u = uW)
    (aW : Model uW)
    (haW : aW = ({ P := a.P, j := ι ≫ a.j, p := a.p, fac := by rw [Category.assoc, a.fac, huW] } : Model uW))
    [IsFinite aW.p]
    [LocallyOfFiniteType (a.p ≫ w)] [LocallyOfFiniteType (aW.p ≫ w)]
    [TopologicalSpace.NoetherianSpace W] [IsLocallyNoetherian T]
    (hq : LocallyProjective K a.p) (hqW : LocallyProjective K aW.p) (hr : LocallyProjective K (𝟙 X))
    (h : aW.j ≫ aW.p = ((ι ≫ 𝟙 X) ≫ a.j) ≫ a.p)
    (hd : ∀ s : T, topologicalKrullDim ↥((a.j ≫ a.p).base ⁻¹' {s}) ≤ (0 : ℕ)) (hS : IsUnit (ℓ : Γ(T, ⊤)))
    (hG : LerayLevelDiagram (CurveTr.Dsh ℓ W ⋙ Sp (SmallEtaleAbelianSheaf W) 0))
    [∀ ν, ((lerayShriekAb ι (𝟙 X)).obj ((CurveTr.Dsh ℓ W ⋙ Sp _ 0).obj ν)).IsLE ((2 * 0 : ℕ) : ℤ)]
    (ht : ∀ (ν : ℕ) (m : ℤ), ∃ N : ℕ, (ℓ ^ N) • 𝟙 ((Hp _ m).obj
      ((lerayShriekAb ι (𝟙 X)).obj ((CurveTr.Dsh ℓ W ⋙ Sp _ 0).obj ν))) = 0) (ν : ℕ)
    (E : CurveTr.Dsh ℓ W ⋙ RfShriek.higher aW.j aW.p (2 * (0 + 0)) ≅
      CurveTr.Dsh ℓ W ⋙ RfShriek.higher ι (𝟙 X) (2 * 0) ⋙ RfShriek.higher a.j a.p (2 * 0))
    (hE : E = lerayShriekCorner w aW.j aW.p a.j a.p ι (𝟙 X) hqW hq hr h 0 0 ℓ hd hS (CurveTr.Dsh ℓ W) hG ht)
    (Q : Const W ⋙ RfShriek.higher aW.j aW.p 0 ⟶ Const T)
    (hQ : Q = qfTraceConst aW) :
    E.hom.app ν ≫
        (RfShriek.higher a.j a.p (2 * 0)).map ((openCounitLevels ℓ ι).app ν) ≫
          ((qfTraceConst a).app ((CurveTr.Lseq ℓ).obj ν) :
            (RfShriek.higher a.j a.p (2 * 0)).obj ((CurveTr.Dsh ℓ X).obj ν) ⟶ _) =
      Q.app ((CurveTr.Lseq ℓ).obj ν) := by
  subst haW
  exact WeilConjectures.Etale.varThree_degreeZero_restrict_open_corner ℓ w ι a huW hq hr h hd hS hG ht ν E hE Q hQ

private theorem rb_shape {D ℰ 𝒜 ℬ 𝒞 : Type*} [Category* D] [Category* ℰ] [Category* 𝒜] [Category* ℬ]
    [Category* 𝒞] (L : D ⥤ ℰ) (K₀ : ℰ ⥤ 𝒜) (Ra : 𝒜 ⥤ ℬ) (K₁ : ℰ ⥤ ℬ) (RC : ℬ ⥤ 𝒞) (Rc : 𝒜 ⥤ 𝒞)
    {H : D ⥤ 𝒞} (E : (L ⋙ K₀) ⋙ Rc ≅ (L ⋙ K₀) ⋙ Ra ⋙ RC) (q : K₀ ⋙ Ra ⟶ K₁) (T : (L ⋙ K₁) ⋙ RC ⟶ H)
    (x : D) :
    (E.hom ≫ (Functor.associator (L ⋙ K₀) Ra RC).inv ≫
        Functor.whiskerRight ((Functor.associator L K₀ Ra).hom ≫ Functor.whiskerLeft L q) RC ≫ T).app x =
      E.hom.app x ≫ RC.map (q.app (L.obj x)) ≫ T.app x := by
  simp

private theorem rb_final {𝒮 : Type*} [Category* 𝒮] {s₀ s₁ s₂ s₃ t : 𝒮}
    {y : 𝒮} (e1 : s₀ ⟶ s₁) (k : s₁ ⟶ s₂) (eX : s₂ ⟶ s₃) (σ : s₃ ⟶ y) (eW : s₀ ⟶ t) (σW : t ⟶ y)
    {z : 𝒮} (T : y ⟶ z) (h : e1 ≫ k ≫ eX ≫ σ = eW ≫ σW) :
    e1 ≫ k ≫ eX ≫ σ ≫ T = eW ≫ σW ≫ T := by
  simp only [← Category.assoc] at h ⊢; rw [h]

set_option backward.isDefEq.respectTransparency.types false in

private theorem rb_read (ℓ : ℕ) [Fact ℓ.Prime] {K : Type} [Field K] [IsAlgClosed K]
    (hℓ : (ℓ : K) ≠ 0) (A : Type) [CommRing A] [Algebra K A] [Algebra.FiniteType K A] (d : ℕ)
    {X : Scheme.{0}} [TopologicalSpace.NoetherianSpace X] (u : X ⟶ Spec (.of (MvPolynomial (Fin d) A)))
    [Flat u] [LocallyOfFinitePresentation u] [LocallyQuasiFinite u]
    (a : Model u) [IsFinite a.p] (ha : LocallyProjective K a.p)
    (C : Model (Spec.map (CommRingCat.ofHom (algebraMap A (MvPolynomial (Fin d) A)))))
    (hC : LocallyProjective K C.p)
    {f : X ⟶ Spec (.of A)} (hf : u ≫ Spec.map (CommRingCat.ofHom (algebraMap A (MvPolynomial (Fin d) A))) = f)
    (c : Model f) (hc : LocallyProjective K c.p)
    [IsLocallyNoetherian (Spec (.of A))] [IsLocallyNoetherian (Spec (.of (MvPolynomial (Fin d) A)))]
    [LocallyOfFiniteType (c.p ≫ Spec.map (CommRingCat.ofHom (algebraMap K A)))]
    [LocallyOfFiniteType (C.p ≫ Spec.map (CommRingCat.ofHom (algebraMap K A)))]
    (hfac : c.j ≫ c.p = ((a.j ≫ a.p) ≫ C.j) ≫ C.p)
    (hdC : ∀ s : Spec (.of A), topologicalKrullDim ↥((C.j ≫ C.p).base ⁻¹' {s}) ≤ d)
    (hda : ∀ y : Spec (.of (MvPolynomial (Fin d) A)), topologicalKrullDim ↥((a.j ≫ a.p).base ⁻¹' {y}) ≤ (0 : ℕ))
    (hY : IsUnit (ℓ : Γ(Spec (.of (MvPolynomial (Fin d) A)), ⊤))) (hS : IsUnit (ℓ : Γ(Spec (.of A), ⊤)))
    [∀ x, ((lerayShriekAb a.j a.p).obj ((CurveTr.Dsh ℓ X ⋙ Sp _ 0).obj x)).IsLE ((2 * 0 : ℕ) : ℤ)] (ν : ℕ) :
    (relativeChartAt ℓ hℓ A d u a ha C hC hf c hc).app ν =
      (@id (CurveTr.Dsh ℓ X ⋙ RfShriek.higher c.j c.p (2 * (d + 0)) ≅
          CurveTr.Dsh ℓ X ⋙ RfShriek.higher a.j a.p (2 * 0) ⋙ RfShriek.higher C.j C.p (2 * d))
        (lerayShriekCorner (Spec.map (CommRingCat.ofHom (algebraMap K A))) c.j c.p C.j C.p a.j a.p hc hC ha hfac
          d 0 ℓ hdC hS (CurveTr.Dsh ℓ X) (constantLevelComplex_isLevel ℓ X)
          (fun x b => constantLevelShriek_isPrimary ℓ a.j a.p x b))).hom.app ν ≫
        (RfShriek.higher C.j C.p (2 * d)).map ((qfTraceConst a).app ((CurveTr.Lseq ℓ).obj ν) :
          (RfShriek.higher a.j a.p (2 * 0)).obj ((CurveTr.Dsh ℓ X).obj ν) ⟶ _) ≫
        (relativeAffineSpaceTop ℓ hℓ A d C hC).hom.app ν := by
  have h1 : relativeChartAt ℓ hℓ A d u a ha C hC hf c hc =
      ((lerayNativeLevelsNatIso (Spec.map (CommRingCat.ofHom (algebraMap K A))) c.j c.p C.j C.p a.j a.p hc hC ha
          hfac d 0 ℓ hdC hda hY hS :
          CurveTr.Dsh ℓ X ⋙ RfShriek.higher c.j c.p (2 * d) ≅
            CurveTr.Dsh ℓ X ⋙ higher a 0 ⋙ RfShriek.higher C.j C.p (2 * d)).hom ≫
        (Functor.associator _ _ _).inv ≫ Functor.whiskerRight ((Functor.associator _ _ _).hom ≫
          Functor.whiskerLeft (CurveTr.Lseq ℓ) (qfTraceConst a)) (RfShriek.higher C.j C.p (2 * d)) ≫
        (relativeAffineSpaceTop ℓ hℓ A d C hC).hom) := rfl
  rw [h1, lerayNativeLevelsNatIso_eq_shriekCorner]
  exact rb_shape _ _ _ _ _ _ _ _ _ ν

set_option backward.isDefEq.respectTransparency.types false in

/-- Restriction of the chart trace to an open subset, through the explicit Leray corner -/
theorem _root_.solution (ℓ : ℕ) [Fact ℓ.Prime] {K : Type} [Field K] [IsAlgClosed K]
    (hℓ : (ℓ : K) ≠ 0) (A : Type) [CommRing A] [Algebra K A] [Algebra.FiniteType K A] (d : ℕ)
    {X W : Scheme.{0}} [TopologicalSpace.NoetherianSpace X] [TopologicalSpace.NoetherianSpace W]
    (ι : W ⟶ X) [IsOpenImmersion ι] {f : X ⟶ Spec (.of A)} (c : Model f) (hc : LocallyProjective K c.p)
    {fW : W ⟶ Spec (.of A)} (cW : Model fW) (hcW' : LocallyProjective K cW.p)
    [IsLocallyNoetherian (Spec (.of A))] [IsLocallyNoetherian (Spec (.of (MvPolynomial (Fin d) A)))]
    [LocallyOfFiniteType (Spec.map (CommRingCat.ofHom (algebraMap K A)))]
    (hS : IsUnit (ℓ : Γ(Spec (.of A), ⊤)))
    (hY : IsUnit (ℓ : Γ(Spec (.of (MvPolynomial (Fin d) A)), ⊤)))
    (hι : LocallyProjective K (𝟙 X))
    (hdc : ∀ s : Spec (.of A), topologicalKrullDim ↥((c.j ≫ c.p).base ⁻¹' {s}) ≤ (d + 0 : ℕ))
    (h₁ : cW.j ≫ cW.p = ((ι ≫ 𝟙 X) ≫ c.j) ≫ c.p)
    [∀ x, ((lerayShriekAb ι (𝟙 X)).obj ((CurveTr.Dsh ℓ W ⋙ Sp _ 0).obj x)).IsLE ((2 * 0 : ℕ) : ℤ)]
    (ν : ℕ)
    (E : CurveTr.Dsh ℓ W ⋙ higher cW (2 * d) ≅
      CurveTr.Dsh ℓ W ⋙ RfShriek.higher ι (𝟙 X) 0 ⋙ RfShriek.higher c.j c.p (2 * d))
    (hE : E = (lerayShriekCorner (Spec.map (CommRingCat.ofHom (algebraMap K A)))
      cW.j cW.p c.j c.p ι (𝟙 X) hcW' hc hι h₁ (d + 0) 0 ℓ hdc hS (CurveTr.Dsh ℓ W)
      (constantLevelComplex_isLevel ℓ W) (fun x b => constantLevelShriek_isPrimary ℓ ι (𝟙 X) x b))) :
    ∀ (u : X ⟶ Spec (.of (MvPolynomial (Fin d) A)))
    [Flat u] [LocallyOfFinitePresentation u] [LocallyQuasiFinite u]
    (hu : u ≫ Spec.map (CommRingCat.ofHom (algebraMap A (MvPolynomial (Fin d) A))) = f)
    (a : Model u) [IsFinite a.p] (ha : LocallyProjective K a.p)
    (C : Model (Spec.map (CommRingCat.ofHom (algebraMap A (MvPolynomial (Fin d) A)))))
    (hC : LocallyProjective K C.p)
    (uW : W ⟶ Spec (.of (MvPolynomial (Fin d) A)))
    [Flat uW] [LocallyOfFinitePresentation uW] [LocallyQuasiFinite uW] (huW : ι ≫ u = uW)
    (hufW : uW ≫ Spec.map (CommRingCat.ofHom (algebraMap A (MvPolynomial (Fin d) A))) = fW)
    (aW : Model uW)
    (haW : aW = ({ P := a.P, j := ι ≫ a.j, p := a.p, fac := by rw [Category.assoc, a.fac, huW] } : Model uW))
    [IsFinite aW.p] (haW' : LocallyProjective K aW.p),
    E.hom.app ν ≫ (RfShriek.higher c.j c.p (2 * d)).map ((openCounitLevels ℓ ι).app ν) ≫
        (relativeChartAt ℓ hℓ A d u a ha C hC hu c hc).app ν =
      (relativeChartAt ℓ hℓ A d uW aW haW' C hC hufW cW hcW').app ν := by
  intro u _ _ _ hu a _ ha C hC uW _ _ _ huW hufW aW haW _ haW'
  haveI : ∀ x, ((lerayShriekAb a.j a.p).obj ((CurveTr.Dsh ℓ X ⋙ Sp _ 0).obj x)).IsLE ((2 * 0 : ℕ) : ℤ) :=
    fun x => finiteFirst_isLE_first ℓ a.j a.p x
  haveI : ∀ x, ((lerayShriekAb aW.j aW.p).obj ((CurveTr.Dsh ℓ W ⋙ Sp _ 0).obj x)).IsLE ((2 * 0 : ℕ) : ℤ) :=
    fun x => finiteFirst_isLE_first ℓ aW.j aW.p x
  haveI : SmoothOfRelativeDimension d (C.j ≫ C.p) := C.fac.symm ▸ relativePolynomial_smooth A d
  have hdC (s : Spec (.of A)) : topologicalKrullDim ↥((C.j ≫ C.p).base ⁻¹' {s}) ≤ d :=
    SmoothOfRelativeDimension.topologicalKrullDim_preimage_singleton_le (C.j ≫ C.p) d s
  have hda (y : Spec (.of (MvPolynomial (Fin d) A))) :
      topologicalKrullDim ↥((a.j ≫ a.p).base ⁻¹' {y}) ≤ (0 : ℕ) := by
    have hfin : LocallyQuasiFinite (a.j ≫ a.p) := a.fac.symm ▸ inferInstanceAs (LocallyQuasiFinite u)
    have hdis := (a.j ≫ a.p).isDiscrete_preimage_singleton y
    have : DiscreteTopology ↥((a.j ≫ a.p).base ⁻¹' {y}) := isDiscrete_iff_discreteTopology.mp hdis
    exact topologicalKrullDim_zero_of_discreteTopology _
  have hdaW (y : Spec (.of (MvPolynomial (Fin d) A))) :
      topologicalKrullDim ↥((aW.j ≫ aW.p).base ⁻¹' {y}) ≤ (0 : ℕ) := by
    rw [aW.fac]
    have hdis := uW.isDiscrete_preimage_singleton y
    have : DiscreteTopology ↥(uW.base ⁻¹' {y}) := isDiscrete_iff_discreteTopology.mp hdis
    exact topologicalKrullDim_zero_of_discreteTopology _
  have hfacX : c.j ≫ c.p = ((a.j ≫ a.p) ≫ C.j) ≫ C.p := by
    rw [c.fac, a.fac, Category.assoc, C.fac, hu]
  have hfacW : cW.j ≫ cW.p = ((aW.j ≫ aW.p) ≫ C.j) ≫ C.p := by
    rw [cW.fac, aW.fac, Category.assoc, C.fac, hufW]
  have h₄ : aW.j ≫ aW.p = ((ι ≫ 𝟙 X) ≫ a.j) ≫ a.p := by
    rw [Category.comp_id, Category.assoc, a.fac, aW.fac, huW]
  have hVar := lerayShriekCorner_open_qfTraceConst_model ℓ
    (C.j ≫ C.p ≫ Spec.map (CommRingCat.ofHom (algebraMap K A))) ι a huW aW haW ha haW' hι h₄ hda hY
    (constantLevelComplex_isLevel ℓ W) (fun x b => constantLevelShriek_isPrimary ℓ ι (𝟙 X) x b) ν _ rfl _ rfl
  have hq := WeilConjectures.Etale.chartOpen_cornerIdentity_models_corner ℓ (Spec.map (CommRingCat.ofHom (algebraMap K A))) ι
    c.j c.p cW.j cW.p a aW C.j C.p hc hcW' ha haW' hC hι h₁ hfacX hfacW h₄ d hdc hdC hda hS hY ν _
    (by simp only [Functor.associator_inv_app, Category.id_comp]; exact hVar)
  rw [hE, rb_read ℓ hℓ A d u a ha C hC hu c hc hfacX hdC hda hY hS ν,
    rb_read ℓ hℓ A d uW aW haW' C hC hufW cW hcW' hfacW hdC hdaW hY hS ν]
  have hTrace := rb_final _ _ _ _ _ _ ((relativeAffineSpaceTop ℓ hℓ A d C hC).hom.app ν) hq
  dsimp only [id, Nat.add_zero, Nat.mul_zero, Functor.comp_obj, higher] at hTrace ⊢
  exact hTrace

end WeilConjectures.Etale
end

end
