-- Prove2me | solution 1 for WeilConjectures.Etale.etaleChart_square_iso_same
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-04T14:23:58.263665+00:00
-- url     : https://prove2.me/submissions/f564e239-bfb5-4400-a1bf-2b87e48e6b7c

import Mathlib
import Definitions.hex_56.hex_f5.Def_WeilConjectures_Etale_RelativeChartAtHeavy
import Theorems.hex_98.hex_0d.Thm_WeilConjectures_Etale_finiteFirst_isLE_composite
import Theorems.hex_02.hex_c3.Thm_WeilConjectures_Etale_finiteFirst_isLE_first
import Theorems.hex_bc.hex_3b.Thm_WeilConjectures_Etale_finiteFirst_isLE_second
import Theorems.hex_77.hex_7e.Thm_WeilConjectures_Etale_finiteFirst_isLE_total
import Theorems.hex_26.hex_58.Thm_WeilConjectures_Etale_lerayNativeLevelsNatIso_eq_shriekCorner
import Theorems.hex_13.hex_b2.Thm_WeilConjectures_Etale_etaleChart_square_core
import Theorems.hex_24.hex_8b.Thm_WeilConjectures_Etale_etaleChartAt_level_read_of_objIso

set_option maxHeartbeats 400000

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.etaleChart_square_iso_same`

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

local notation "Sp" => DerivedCategory.Plus.singleFunctor

namespace WeilConjectures.Etale

attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale

private theorem pc_rb_shape {D ℰ 𝒜 ℬ 𝒞 : Type*} [Category* D] [Category* ℰ] [Category* 𝒜] [Category* ℬ]
    [Category* 𝒞] (L : D ⥤ ℰ) (K₀ : ℰ ⥤ 𝒜) (Ra : 𝒜 ⥤ ℬ) (K₁ : ℰ ⥤ ℬ) (RC : ℬ ⥤ 𝒞) (Rc : 𝒜 ⥤ 𝒞)
    {H : D ⥤ 𝒞} (E : (L ⋙ K₀) ⋙ Rc ≅ (L ⋙ K₀) ⋙ Ra ⋙ RC) (q : K₀ ⋙ Ra ⟶ K₁) (T : (L ⋙ K₁) ⋙ RC ⟶ H)
    (x : D) :
    (E.hom ≫ (Functor.associator (L ⋙ K₀) Ra RC).inv ≫
        Functor.whiskerRight ((Functor.associator L K₀ Ra).hom ≫ Functor.whiskerLeft L q) RC ≫ T).app x =
      E.hom.app x ≫ RC.map (q.app (L.obj x)) ≫ T.app x := by
  simp

section D337

attribute [local instance 2000] CommRing.toCommSemiring

set_option backward.isDefEq.respectTransparency.types false in

private theorem pc_rb_read (ℓ : ℕ) [Fact ℓ.Prime] {K : Type} [Field K] [IsAlgClosed K]
    (hℓ : (ℓ : K) ≠ 0) (d : ℕ)
    {X : Scheme.{0}} [TopologicalSpace.NoetherianSpace X] (u : X ⟶ Spec (.of (MvPolynomial (Fin d) K)))
    [Flat u] [LocallyOfFinitePresentation u] [LocallyQuasiFinite u]
    (a : Model u) [IsFinite a.p] (ha : LocallyProjective K a.p)
    (C : Model (Spec.map (CommRingCat.ofHom (algebraMap K (MvPolynomial (Fin d) K)))))
    (hC : LocallyProjective K C.p)
    {f : X ⟶ Spec (.of K)} (hf : u ≫ Spec.map (CommRingCat.ofHom (algebraMap K (MvPolynomial (Fin d) K))) = f)
    (c : Model f) (hc : LocallyProjective K c.p)
    [IsLocallyNoetherian (Spec (.of K))] [IsLocallyNoetherian (Spec (.of (MvPolynomial (Fin d) K)))]
    [LocallyOfFiniteType (c.p ≫ Spec.map (CommRingCat.ofHom (algebraMap K K)))]
    [LocallyOfFiniteType (C.p ≫ Spec.map (CommRingCat.ofHom (algebraMap K K)))]
    (hfac : c.j ≫ c.p = ((a.j ≫ a.p) ≫ C.j) ≫ C.p)
    (hdC : ∀ s : Spec (.of K), topologicalKrullDim ↥((C.j ≫ C.p).base ⁻¹' {s}) ≤ d)
    (hda : ∀ y : Spec (.of (MvPolynomial (Fin d) K)), topologicalKrullDim ↥((a.j ≫ a.p).base ⁻¹' {y}) ≤ (0 : ℕ))
    (hY : IsUnit (ℓ : Γ(Spec (.of (MvPolynomial (Fin d) K)), ⊤))) (hS : IsUnit (ℓ : Γ(Spec (.of K), ⊤)))
    [∀ x, ((lerayShriekAb a.j a.p).obj ((CurveTr.Dsh ℓ X ⋙ Sp _ 0).obj x)).IsLE ((2 * 0 : ℕ) : ℤ)] (ν : ℕ) :
    (relativeChartAt ℓ hℓ K d u a ha C hC hf c hc).app ν =
      (lerayShriekCorner (Spec.map (CommRingCat.ofHom (algebraMap K K))) c.j c.p C.j C.p a.j a.p hc hC ha hfac
          d 0 ℓ hdC hS (CurveTr.Dsh ℓ X) (constantLevelComplex_isLevel ℓ X)
          (fun x b => constantLevelShriek_isPrimary ℓ a.j a.p x b)).hom.app ν ≫
        (RfShriek.higher C.j C.p (2 * d)).map ((qfTraceConst a).app ((CurveTr.Lseq ℓ).obj ν) :
          (RfShriek.higher a.j a.p (2 * 0)).obj ((CurveTr.Dsh ℓ X).obj ν) ⟶ _) ≫
        (relativeAffineSpaceTop ℓ hℓ K d C hC).hom.app ν := by
  have h1 : relativeChartAt ℓ hℓ K d u a ha C hC hf c hc =
      ((lerayNativeLevelsNatIso (Spec.map (CommRingCat.ofHom (algebraMap K K))) c.j c.p C.j C.p a.j a.p hc hC ha
          hfac d 0 ℓ hdC hda hY hS :
          CurveTr.Dsh ℓ X ⋙ RfShriek.higher c.j c.p (2 * d) ≅
            CurveTr.Dsh ℓ X ⋙ higher a 0 ⋙ RfShriek.higher C.j C.p (2 * d)).hom ≫
        (Functor.associator _ _ _).inv ≫ Functor.whiskerRight ((Functor.associator _ _ _).hom ≫
          Functor.whiskerLeft (CurveTr.Lseq ℓ) (qfTraceConst a)) (RfShriek.higher C.j C.p (2 * d)) ≫
        (relativeAffineSpaceTop ℓ hℓ K d C hC).hom) := rfl
  rw [h1, lerayNativeLevelsNatIso_eq_shriekCorner]
  exact pc_rb_shape _ _ _ _ _ _ _ _ _ ν

set_option maxHeartbeats 300000 in
set_option backward.isDefEq.respectTransparency.types false in

/-- The square (2.9.3) for an automorphism of the base field with the same model on both sides -/
theorem _root_.solution (ℓ : ℕ) [Fact ℓ.Prime] {K : Type} [Field K] [IsAlgClosed K]
    (hℓ : (ℓ : K) ≠ 0) (ψ : K →ₐ[K] K) (e : ℕ)
    (u : Spec (.of K) ⟶ Spec (.of K)) (hψ : Spec.map (CommRingCat.ofHom ψ.toRingHom) = u)
    (hue : Etale u) [Flat u] [LocallyOfFinitePresentation u] [LocallyQuasiFinite u]
    (u' : Spec (.of (MvPolynomial (Fin e) K)) ⟶ Spec (.of (MvPolynomial (Fin e) K)))
    (hψ' : Spec.map (CommRingCat.ofHom (MvPolynomial.map (σ := Fin e) ψ.toRingHom)) = u')
    [Flat u'] [LocallyOfFinitePresentation u'] [LocallyQuasiFinite u']
    [TopologicalSpace.NoetherianSpace (Spec (.of (MvPolynomial (Fin e) K)))]
    (m' : Model u') [IsFinite m'.p] (hm' : LocallyProjective K m'.p)
    (m : Model u) [IsFinite m.p] (hm : LocallyProjective K m.p)
    (C' : Model (Spec.map (CommRingCat.ofHom (algebraMap K (MvPolynomial (Fin e) K)))))
    (hC' : LocallyProjective K C'.p)
    {f : Spec (.of (MvPolynomial (Fin e) K)) ⟶ Spec (.of K)}
    (hf : u' ≫ Spec.map (CommRingCat.ofHom (algebraMap K (MvPolynomial (Fin e) K))) = f)
    (hf' : Spec.map (CommRingCat.ofHom (algebraMap K (MvPolynomial (Fin e) K))) ≫ u = f)
    (c : Model f) (hc : LocallyProjective K c.p) :
    relativeChartAt ℓ hℓ K e u' m' hm' C' hC' hf c hc = etaleChartAt ℓ hℓ K K e u m hm C' hC' hf' c hc := by

  have hψid : ψ = AlgHom.id K K := AlgHom.ext fun x => by simpa using ψ.commutes x
  have hu1 : u = 𝟙 _ := by
    rw [← hψ, hψid]
    exact (congrArg Spec.map (CommRingCat.ofHom_id (R := K))).trans (Spec.map_id _)
  have hu'1 : u' = 𝟙 _ := by
    rw [← hψ', hψid]
    have : MvPolynomial.map (σ := Fin e) (AlgHom.id K K).toRingHom = RingHom.id _ := RingHom.ext MvPolynomial.map_id
    rw [this]
    exact (congrArg Spec.map CommRingCat.ofHom_id).trans (Spec.map_id _)

  have : IsNoetherianRing K := inferInstance
  have : IsNoetherianRing (MvPolynomial (Fin e) K) := inferInstance
  have : IsLocallyNoetherian (Spec (.of K)) := inferInstance
  have : IsLocallyNoetherian (Spec (.of (MvPolynomial (Fin e) K))) := inferInstance
  have : LocallyOfFiniteType (Spec.map (CommRingCat.ofHom (algebraMap K K))) := by
    rw [HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)]
    exact RingHom.finiteType_algebraMap.mpr inferInstance
  have : SmoothOfRelativeDimension e (C'.j ≫ C'.p) := C'.fac.symm ▸ relativePolynomial_smooth K e
  have hdC (s : Spec (.of K)) : topologicalKrullDim ↥((C'.j ≫ C'.p).base ⁻¹' {s}) ≤ e :=
    SmoothOfRelativeDimension.topologicalKrullDim_preimage_singleton_le (C'.j ≫ C'.p) e s
  have hdC0 (s : Spec (.of K)) : topologicalKrullDim ↥((C'.j ≫ C'.p).base ⁻¹' {s}) ≤ (0 + e : ℕ) := by
    rw [Nat.zero_add]; exact hdC s
  have hdm' (y : Spec (.of (MvPolynomial (Fin e) K))) :
      topologicalKrullDim ↥((m'.j ≫ m'.p).base ⁻¹' {y}) ≤ (0 : ℕ) := by
    have hfin : LocallyQuasiFinite (m'.j ≫ m'.p) := m'.fac.symm ▸ inferInstanceAs (LocallyQuasiFinite u')
    have hdis := (m'.j ≫ m'.p).isDiscrete_preimage_singleton y
    have : DiscreteTopology ↥((m'.j ≫ m'.p).base ⁻¹' {y}) := isDiscrete_iff_discreteTopology.mp hdis
    exact topologicalKrullDim_zero_of_discreteTopology _
  have hdm (y : Spec (.of K)) : topologicalKrullDim ↥((m.j ≫ m.p).base ⁻¹' {y}) ≤ (0 : ℕ) := by
    have hfin : LocallyQuasiFinite (m.j ≫ m.p) := m.fac.symm ▸ inferInstanceAs (LocallyQuasiFinite u)
    have hdis := (m.j ≫ m.p).isDiscrete_preimage_singleton y
    have : DiscreteTopology ↥((m.j ≫ m.p).base ⁻¹' {y}) := isDiscrete_iff_discreteTopology.mp hdis
    exact topologicalKrullDim_zero_of_discreteTopology _
  have hS : IsUnit (ℓ : Γ(Spec (.of K), ⊤)) := isUnit_natCast (Spec.map (CommRingCat.ofHom (algebraMap K K))) ℓ hℓ
  have hY : IsUnit (ℓ : Γ(Spec (.of (MvPolynomial (Fin e) K)), ⊤)) := isUnit_natCast (Spec.map (CommRingCat.ofHom (algebraMap K (MvPolynomial (Fin e) K))) ≫
    Spec.map (CommRingCat.ofHom (algebraMap K K))) ℓ hℓ

  have h₁ : c.j ≫ c.p = ((m'.j ≫ m'.p) ≫ C'.j) ≫ C'.p := by
    rw [c.fac, m'.fac, Category.assoc, C'.fac, hf]
  have h₂ : C'.j ≫ C'.p = ((C'.j ≫ C'.p) ≫ m.j) ≫ m.p := by
    rw [Category.assoc, m.fac, hu1, Category.comp_id]
  have h₃ : c.j ≫ c.p = ((C'.j ≫ C'.p) ≫ m.j) ≫ m.p := by
    rw [c.fac, Category.assoc, m.fac, C'.fac, hf']
  have h₄ : C'.j ≫ C'.p = ((m'.j ≫ m'.p) ≫ C'.j) ≫ C'.p := by
    rw [m'.fac, hu'1, Category.id_comp]

  have instL : ∀ x, ((lerayShriekAb m'.j m'.p).obj
      ((CurveTr.Dsh ℓ (Spec (.of (MvPolynomial (Fin e) K))) ⋙ Sp _ 0).obj x)).IsLE ((2 * 0 : ℕ) : ℤ) :=
    fun x => finiteFirst_isLE_first ℓ m'.j m'.p x
  have instC : ∀ x, ((lerayShriekAb C'.j C'.p).obj
      ((CurveTr.Dsh ℓ (Spec (.of (MvPolynomial (Fin e) K))) ⋙ Sp _ 0).obj x)).IsLE ((2 * e : ℕ) : ℤ) :=
    fun x => finiteFirst_isLE_total ℓ (Spec.map (CommRingCat.ofHom (algebraMap K K))) m'.j m'.p C'.j C'.p C'.j C'.p hm' hC' hC' h₄ e hdC hS x
  have : ∀ x, ((lerayShriekAb C'.j C'.p).obj
      (((CurveTr.Dsh ℓ (Spec (.of (MvPolynomial (Fin e) K))) ⋙ RfShriek.higher m'.j m'.p (2 * 0)) ⋙
        Sp _ 0).obj x)).IsLE ((2 * e : ℕ) : ℤ) :=
    fun x => finiteFirst_isLE_second ℓ m'.j m'.p C'.j C'.p hC' e hdC hS x
  have : ∀ x, ((lerayShriekAb C'.j C'.p).obj ((lerayShriekAb m'.j m'.p).obj
      ((CurveTr.Dsh ℓ (Spec (.of (MvPolynomial (Fin e) K))) ⋙ Sp _ 0).obj x))).IsLE ((2 * e : ℕ) : ℤ) :=
    fun x => finiteFirst_isLE_composite ℓ m'.j m'.p C'.j C'.p hC' e hdC hS x
  refine NatTrans.ext (funext fun ν => ?_)
  rw [pc_rb_read ℓ hℓ e u' m' hm' C' hC' hf c hc h₁ hdC hdm' hY hS ν,
    WeilConjectures.Etale.etaleChartAt_level_read_of_objIso ℓ hℓ e u m hm C' hC' hf' c hc h₃ hdm hdC hS hS ν]
  exact WeilConjectures.Etale.etaleChart_square_core ℓ (Spec.map (CommRingCat.ofHom (algebraMap K K))) c.j c.p C'.j C'.p hu'1 m' hu1 m hc hC' hm' hm h₁ h₂ h₃ h₄ e hdC hdC0 hdm hS ν
    ((relativeAffineSpaceTop ℓ hℓ K e C' hC').hom.app ν)

end D337

end WeilConjectures.Etale
end

end
