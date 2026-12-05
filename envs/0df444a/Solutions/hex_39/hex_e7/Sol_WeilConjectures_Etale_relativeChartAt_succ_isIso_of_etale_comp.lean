-- Prove2me | solution 1 for WeilConjectures.Etale.relativeChartAt_succ_isIso_of_etale_comp
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-05T07:51:52.80228+00:00
-- url     : https://prove2.me/submissions/a3457953-8adc-4f96-95bc-3a32410bf38e

import Mathlib
import Definitions.hex_3a.hex_20.Def_WeilConjectures_PoincareDuality_FundSuccProjective
import Theorems.hex_02.hex_c3.Thm_WeilConjectures_Etale_finiteFirst_isLE_first
import Theorems.hex_77.hex_7e.Thm_WeilConjectures_Etale_finiteFirst_isLE_total
import Theorems.hex_26.hex_58.Thm_WeilConjectures_Etale_lerayNativeLevelsNatIso_eq_shriekCorner
import Theorems.hex_46.hex_73.Thm_WeilConjectures_Etale_relativeChartAt_one_conj_chartLineAt
import Theorems.hex_27.hex_43.Thm_WeilConjectures_Etale_relativeChartAt_one_etale_comp
import Theorems.hex_1d.hex_df.Thm_WeilConjectures_Etale_relativeChartAt_succ_eq_line

set_option maxHeartbeats 400000

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.relativeChartAt_succ_isIso_of_etale_comp`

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

attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale

namespace WeilConjectures.Etale

@[reducible] private def vvAlgOf {K B C : Type} [CommSemiring K] [Semiring B] [Semiring C] [i : Algebra K B]
    [Algebra K C] (_ : B →ₐ[K] C) : Algebra K B := i

private theorem vv_lpfin {K : Type} [Field K] (B : Type) [CommRing B] [Algebra K B] [Algebra.FiniteType K B] [IsNoetherianRing B] {Z : Scheme.{0}}
    (p : Z ⟶ Spec (.of (Polynomial B))) [IsFinite p] : LocallyProjective K p := by
  have : IsIso (WeilConjectures.TraceFormula.Additivity.PN.toSpec (Polynomial B) 0) := by
    rw [WeilConjectures.TraceFormula.Additivity.PN.toSpec_eq_π]; infer_instance
  let e := inv (WeilConjectures.TraceFormula.Additivity.PN.toSpec (Polynomial B) 0)
  have : IsProper (p ≫ 𝟙 _) := by rw [Category.comp_id]; infer_instance
  obtain ⟨m, ιZ, hZ, hZπ⟩ := WeilConjectures.PoincareDuality.FundSucc.exists_closedImmersion_PN_of_finite
    (𝟙 (Spec (.of (Polynomial B)))) p 0 e (by simp [e])
  have : IsClosedImmersion ιZ := hZ
  exact WeilConjectures.PoincareDuality.FundSucc.locallyProjective_of_closedImmersion K (Polynomial B)
    p m ιZ (by rw [hZπ, Category.comp_id])

private theorem vv_read8 {C D E F : Type*} [Category* C] [Category* D] [Category* E] [Category* F]
    (A : C ⥤ D) (B : D ⥤ E) (H : E ⥤ F) {S : C ⥤ F} {T : C ⥤ E} {W : C ⥤ F}
    (α : S ⟶ A ⋙ B ⋙ H) (Z : A ⋙ B ⟶ T) (δ : T ⋙ H ⟶ W) (ν : C) :
    (α ≫ (Functor.associator A B H).inv ≫ Functor.whiskerRight Z H ≫ δ).app ν =
      α.app ν ≫ H.map (Z.app ν) ≫ δ.app ν := by
  simp

private theorem vv_shape {D ℰ 𝒜 ℬ 𝒞 : Type*} [Category* D] [Category* ℰ] [Category* 𝒜] [Category* ℬ]
    [Category* 𝒞] (L : D ⥤ ℰ) (K₀ : ℰ ⥤ 𝒜) (Ra : 𝒜 ⥤ ℬ) (K₁ : ℰ ⥤ ℬ) (RC : ℬ ⥤ 𝒞) (Rc : 𝒜 ⥤ 𝒞)
    {H : D ⥤ 𝒞} (E : (L ⋙ K₀) ⋙ Rc ≅ (L ⋙ K₀) ⋙ Ra ⋙ RC) (q : K₀ ⋙ Ra ⟶ K₁) (T : (L ⋙ K₁) ⋙ RC ⟶ H)
    (x : D) :
    (E.hom ≫ (Functor.associator (L ⋙ K₀) Ra RC).inv ≫
        Functor.whiskerRight ((Functor.associator L K₀ Ra).hom ≫ Functor.whiskerLeft L q) RC ≫ T).app x =
      E.hom.app x ≫ RC.map (q.app (L.obj x)) ≫ T.app x := by
  simp

set_option backward.isDefEq.respectTransparency.types false in

private theorem vv_read (ℓ : ℕ) [Fact ℓ.Prime] {K : Type} [Field K] [IsAlgClosed K]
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
  exact vv_shape _ _ _ _ _ _ _ _ _ ν

private theorem vv_mid {𝒮 : Type*} [Category* 𝒮] {a b c d : 𝒮} {T : a ⟶ d} {f : a ⟶ b} {M : b ⟶ c}
    {g : c ⟶ d} (h : T = f ≫ M ≫ g) (hT : IsIso T) (hf : IsIso f) (hg : IsIso g) : IsIso M := by
  have e : M = inv f ≫ T ≫ inv g := by rw [h]; simp
  rw [e]; infer_instance

private theorem vv_left {𝒞 𝒴 ℱ 𝒵 : Type*} [Category* 𝒞] [Category* 𝒴] [Category* ℱ] [Category* 𝒵]
    (H : 𝒴 ⥤ ℱ) (Rm : 𝒵 ⥤ 𝒴) {F G : 𝒞 ⥤ 𝒴} {T T' : F ⟶ G} {ν : 𝒞}
    {y0' : 𝒴} {z0 z1 : 𝒵} {γ : F.obj ν ⟶ y0'} {L : y0' ⟶ G.obj ν} {δ : G.obj ν ⟶ G.obj ν}
    {α : F.obj ν ⟶ Rm.obj z0} {Th : z0 ⟶ z1} {σ : Rm.obj z1 ⟶ G.obj ν}
    (hq : T.app ν = γ ≫ L ≫ δ) (hl : T'.app ν = α ≫ Rm.map Th ≫ σ) (hR : T = T')
    (hγ : IsIso γ) (hδ : IsIso δ) (hα : IsIso α)
    (hTh : IsIso Th) (hσ : IsIso (H.map σ)) : IsIso (H.map L) := by
  subst hR
  have hL : L = inv γ ≫ T.app ν ≫ inv δ := by rw [hq]; simp
  rw [hL, hl]
  simp only [Functor.map_comp]
  infer_instance

private theorem vv_fin {𝒞 𝒴 𝒮 : Type*} [Category* 𝒞] [Category* 𝒴] [Category* 𝒮] (H : 𝒴 ⥤ 𝒮)
    {F G : 𝒞 ⥤ 𝒴} {Z Z' : F ⟶ G} {ν : 𝒞} {a d : 𝒮} {T : a ⟶ d} {f : a ⟶ H.obj (F.obj ν)}
    {g : H.obj (G.obj ν) ⟶ d} (h : T = f ≫ H.map (Z.app ν) ≫ g) (hf : IsIso f) (hg : IsIso g)
    (hM : IsIso (H.map (Z'.app ν))) (hZ : Z = Z') : IsIso T := by
  subst hZ; rw [h]; infer_instance

set_option backward.isDefEq.respectTransparency.types false in

/-- (Var 3) for composites with charts: the trace of a composite is an isomorphism -/
theorem _root_.solution (ℓ : ℕ) [Fact ℓ.Prime] {K : Type} [Field K] [IsAlgClosed K]
    (hℓ : (ℓ : K) ≠ 0) (A : Type) [CommRing A] [Algebra K A] [Algebra.FiniteType K A] (n : ℕ)
    {B : Type} [CommRing B] [Algebra K B] [Algebra.FiniteType K B] (ψ : MvPolynomial (Fin n) A →ₐ[K] B)
    [TopologicalSpace.NoetherianSpace (Spec (.of B))]
    (v : Spec (.of B) ⟶ Spec (.of (MvPolynomial (Fin n) A))) (hψ : Spec.map (CommRingCat.ofHom ψ.toRingHom) = v) (hve : Etale v)
    [Flat v] [LocallyOfFinitePresentation v] [LocallyQuasiFinite v]
    (v' : Spec (.of (MvPolynomial (Fin 1) B)) ⟶ Spec (.of (MvPolynomial (Fin 1) (MvPolynomial (Fin n) A))))
    (hψ' : Spec.map (CommRingCat.ofHom (MvPolynomial.map (σ := Fin 1) ψ.toRingHom)) = v')
    [Flat v'] [LocallyOfFinitePresentation v'] [LocallyQuasiFinite v']
    [TopologicalSpace.NoetherianSpace (Spec (.of (MvPolynomial (Fin 1) B)))]
    (m' : Model v') [IsFinite m'.p] (hm' : LocallyProjective K m'.p)
    (CE : Model (Spec.map (CommRingCat.ofHom (algebraMap (MvPolynomial (Fin n) A) (MvPolynomial (Fin 1) (MvPolynomial (Fin n) A))))))
    (hCE : LocallyProjective K CE.p)
    (mv : Model v) [IsFinite mv.p] (hmv : LocallyProjective K mv.p)
    (CB : Model (Spec.map (CommRingCat.ofHom (algebraMap B (MvPolynomial (Fin 1) B)))))
    (hCB : LocallyProjective K CB.p)
    {vPC : CB.P ⟶ CE.P} (hJC : IsPullback v' CB.j CE.j vPC) (hPC : IsPullback vPC CB.p CE.p v)
    {f₁ : Spec (.of (MvPolynomial (Fin 1) B)) ⟶ Spec (.of (MvPolynomial (Fin n) A))}
    (hf₁ : v' ≫ Spec.map (CommRingCat.ofHom (algebraMap (MvPolynomial (Fin n) A) (MvPolynomial (Fin 1) (MvPolynomial (Fin n) A)))) = f₁)
    (hf₁' : Spec.map (CommRingCat.ofHom (algebraMap B (MvPolynomial (Fin 1) B))) ≫ v = f₁)
    (c₁ : Model f₁) (hc₁ : LocallyProjective K c₁.p)
    {U : Scheme.{0}} [TopologicalSpace.NoetherianSpace U]
    (ch : U ⟶ Spec (.of (MvPolynomial (Fin 1) B))) [Flat ch] [LocallyOfFinitePresentation ch]
    [LocallyQuasiFinite ch] (ah : Model ch) [IsFinite ah.p] (hah : LocallyProjective K ah.p)
    {h : U ⟶ Spec (.of B)} (hh : ch ≫ Spec.map (CommRingCat.ofHom (algebraMap B (MvPolynomial (Fin 1) B))) = h)
    (chm : Model h) (hchm : LocallyProjective K chm.p)
    (cE : U ⟶ Spec (.of (MvPolynomial (Fin 1) (MvPolynomial (Fin n) A)))) [Flat cE] [LocallyOfFinitePresentation cE]
    [LocallyQuasiFinite cE] (hcE : ch ≫ v' = cE) (aE : Model cE) [IsFinite aE.p] (haE : LocallyProjective K aE.p)
    {fE : U ⟶ Spec (.of (MvPolynomial (Fin n) A))}
    (hfE : cE ≫ Spec.map (CommRingCat.ofHom (algebraMap (MvPolynomial (Fin n) A) (MvPolynomial (Fin 1) (MvPolynomial (Fin n) A)))) = fE)
    (cEm : Model fE) (hcEm : LocallyProjective K cEm.p)
    {g : Spec (.of B) ⟶ Spec (.of A)}
    (hg : v ≫ Spec.map (CommRingCat.ofHom (algebraMap A (MvPolynomial (Fin n) A))) = g) (cg : Model g) (hcg : LocallyProjective K cg.p)
    (uf : U ⟶ Spec (.of (MvPolynomial (Fin (n + 1)) A))) [Flat uf] [LocallyOfFinitePresentation uf]
    [LocallyQuasiFinite uf] (af : Model uf) [IsFinite af.p] (haf : LocallyProjective K af.p)
    (Cf : Model (Spec.map (CommRingCat.ofHom (algebraMap A (MvPolynomial (Fin (n + 1)) A)))))
    (hCf : LocallyProjective K Cf.p)
    {f : U ⟶ Spec (.of A)}
    (hf : uf ≫ Spec.map (CommRingCat.ofHom (algebraMap A (MvPolynomial (Fin (n + 1)) A))) = f)
    (cf : Model f) (hcf : LocallyProjective K cf.p)
    (hw : (uf ≫ (relativePolynomialSuccIso A n).inv) ≫ (P1.ιU (MvPolynomial (Fin n) A) ≫ P1.π (MvPolynomial (Fin n) A)) = fE)
    (hcE₁ : cE = (uf ≫ (relativePolynomialSuccIso A n).inv) ≫ Spec.map (CommRingCat.ofHom
      (Polynomial.mapRingHom (MvPolynomial.isEmptyRingEquiv (MvPolynomial (Fin n) A) (Fin 0)).toRingHom)) ≫
        (relativePolynomialSuccIso (MvPolynomial (Fin n) A) 0).hom)
    (hfEf : fE ≫ Spec.map (CommRingCat.ofHom (algebraMap A (MvPolynomial (Fin n) A))) = f) (ν : ℕ)
    (hTh : IsIso ((relativeChartAt ℓ hℓ B 1 ch ah hah CB hCB hh chm hchm).app ν))
    (hTg : IsIso ((relativeChartAt ℓ hℓ A n v mv hmv (relativePolynomialModel K A n)
      (relativePolynomialModel_locallyProjective K A n) hg cg hcg).app ν)) :
    IsIso ((relativeChartAt ℓ hℓ A (n + 1) uf af haf Cf hCf hf cf hcf).app ν) := by

  haveI : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing K A
  haveI : IsNoetherianRing (MvPolynomial (Fin n) A) := inferInstance
  haveI : IsLocallyNoetherian (Spec (.of A)) := inferInstance
  haveI : IsLocallyNoetherian (Spec (.of (MvPolynomial (Fin n) A))) := inferInstance
  haveI : LocallyOfFiniteType (Spec.map (CommRingCat.ofHom (algebraMap K A))) := by
    rw [HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)]
    exact RingHom.finiteType_algebraMap.mpr inferInstance
  haveI : LocallyOfFiniteType (Spec.map (CommRingCat.ofHom (algebraMap K (MvPolynomial (Fin n) A)))) := by
    rw [HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)]
    exact RingHom.finiteType_algebraMap.mpr inferInstance
  have hS : IsUnit (ℓ : Γ(Spec (.of A), ⊤)) := isUnit_natCast (Spec.map (CommRingCat.ofHom (algebraMap K A))) ℓ hℓ
  have hEu : IsUnit (ℓ : Γ(Spec (.of (MvPolynomial (Fin n) A)), ⊤)) :=
    isUnit_natCast (Spec.map (CommRingCat.ofHom (algebraMap K (MvPolynomial (Fin n) A)))) ℓ hℓ

  haveI : IsFinite (af.p ≫ (relativePolynomialSuccIso A n).inv) := inferInstance
  have ha₁ : LocallyProjective K (af.p ≫ (relativePolynomialSuccIso A n).inv) := vv_lpfin (MvPolynomial (Fin n) A) _
  have hr₂ : LocallyProjective K (P1.π (MvPolynomial (Fin n) A)) := by
    simpa only [Iso.refl_hom, Category.comp_id] using
      WeilConjectures.TraceFormula.Glue.locallyProjective_P1_π_comp K (MvPolynomial (Fin n) A) (Iso.refl (Spec (.of (MvPolynomial (Fin n) A))))
  haveI : SmoothOfRelativeDimension 1 (P1.ιU (MvPolynomial (Fin n) A) ≫ P1.π (MvPolynomial (Fin n) A)) := by
    simpa only [Nat.zero_add] using (inferInstance :
      SmoothOfRelativeDimension (0 + 1) (P1.ιU (MvPolynomial (Fin n) A) ≫ P1.π (MvPolynomial (Fin n) A)))
  have he (s : Spec (.of (MvPolynomial (Fin n) A))) : topologicalKrullDim
      ↥((P1.ιU (MvPolynomial (Fin n) A) ≫ P1.π (MvPolynomial (Fin n) A)).base ⁻¹' {s}) ≤ ((1 : ℕ) : WithBot ℕ∞) :=
    SmoothOfRelativeDimension.topologicalKrullDim_preimage_singleton_le _ 1 s
  haveI : LocallyOfFiniteType (cEm.p ≫ Spec.map (CommRingCat.ofHom (algebraMap K (MvPolynomial (Fin n) A)))) := inferInstance
  haveI : LocallyOfFiniteType (P1.π (MvPolynomial (Fin n) A) ≫ Spec.map (CommRingCat.ofHom (algebraMap K (MvPolynomial (Fin n) A)))) := inferInstance
  have h₄ : cEm.j ≫ cEm.p = ((af.j ≫ (af.p ≫ (relativePolynomialSuccIso A n).inv)) ≫ P1.ιU (MvPolynomial (Fin n) A)) ≫ P1.π (MvPolynomial (Fin n) A) := by
    rw [cEm.fac, ← hw, ← Category.assoc af.j, af.fac]
    simp only [Category.assoc]
  haveI : ∀ x, ((lerayShriekAb cEm.j cEm.p).obj ((CurveTr.Dsh ℓ U ⋙ Sp _ 0).obj x)).IsLE ((2 * 1 : ℕ) : ℤ) :=
    fun x => finiteFirst_isLE_total ℓ (Spec.map (CommRingCat.ofHom (algebraMap K (MvPolynomial (Fin n) A))))
      af.j (af.p ≫ (relativePolynomialSuccIso A n).inv) (P1.ιU (MvPolynomial (Fin n) A)) (P1.π (MvPolynomial (Fin n) A)) cEm.j cEm.p
      ha₁ hr₂ hcEm h₄ 1 he hEu x
  haveI : LocallyOfFiniteType (cf.p ≫ Spec.map (CommRingCat.ofHom (algebraMap K A))) := inferInstance
  haveI : LocallyOfFiniteType (cg.p ≫ Spec.map (CommRingCat.ofHom (algebraMap K A))) := inferInstance
  haveI : LocallyOfFiniteType ((relativePolynomialModel K A n).p ≫ Spec.map (CommRingCat.ofHom (algebraMap K A))) :=
    inferInstance
  haveI : SmoothOfRelativeDimension n ((relativePolynomialModel K A n).j ≫ (relativePolynomialModel K A n).p) :=
    (relativePolynomialModel K A n).fac.symm ▸ relativePolynomial_smooth A n
  have hdD (s : Spec (.of A)) : topologicalKrullDim
      ↥(((relativePolynomialModel K A n).j ≫ (relativePolynomialModel K A n).p).base ⁻¹' {s}) ≤ (n : ℕ) :=
    SmoothOfRelativeDimension.topologicalKrullDim_preimage_singleton_le
      ((relativePolynomialModel K A n).j ≫ (relativePolynomialModel K A n).p) n s
  have h₃ : cf.j ≫ cf.p = ((cEm.j ≫ cEm.p) ≫ (relativePolynomialModel K A n).j) ≫ (relativePolynomialModel K A n).p := by
    rw [cf.fac, cEm.fac, Category.assoc, (relativePolynomialModel K A n).fac, hfEf]

  have h8a := relativeChartAt_succ_eq_line ℓ hℓ A n uf af haf Cf hCf hf cf hcf ha₁ hw cEm hcEm h₃ hdD hS
  have hTf := (NatTrans.congr_app h8a ν).trans (vv_read8 _ _ _ _ _ _ ν)

  letI iA : Algebra K (MvPolynomial (Fin n) A) := vvAlgOf ψ
  haveI hFT : @Algebra.FiniteType K (MvPolynomial (Fin n) A) _ _ iA := inferInstance

  obtain ⟨γ, δ, hγ, hδ, hq⟩ := relativeChartAt_one_conj_chartLineAt ℓ hℓ (MvPolynomial (Fin n) A)
    (uf ≫ (relativePolynomialSuccIso A n).inv)
    (⟨af.P, af.j, af.p ≫ (relativePolynomialSuccIso A n).inv, by rw [← Category.assoc, af.fac]⟩ :
      Model (uf ≫ (relativePolynomialSuccIso A n).inv)) ha₁ hw cEm hcEm cE hcE₁ aE haE CE hCE hfE ν

  obtain ⟨α, hα, hl⟩ := relativeChartAt_one_etale_comp ℓ hℓ ψ v hψ hve v' hψ' m' hm' CE hCE mv hmv CB hCB hJC hPC
    hf₁ hf₁' c₁ hc₁ ch ah hah hh chm hchm cE hcE aE haE hfE cEm hcEm ν

  have hdm (y : Spec (.of (MvPolynomial (Fin n) A))) : topologicalKrullDim ↥((mv.j ≫ mv.p).base ⁻¹' {y}) ≤ (0 : ℕ) := by
    have hfin : LocallyQuasiFinite (mv.j ≫ mv.p) := mv.fac.symm ▸ inferInstanceAs (LocallyQuasiFinite v)
    have hdis := (mv.j ≫ mv.p).isDiscrete_preimage_singleton y
    have : DiscreteTopology ↥((mv.j ≫ mv.p).base ⁻¹' {y}) := isDiscrete_iff_discreteTopology.mp hdis
    exact topologicalKrullDim_zero_of_discreteTopology _
  have hfacg : cg.j ≫ cg.p = ((mv.j ≫ mv.p) ≫ (relativePolynomialModel K A n).j) ≫ (relativePolynomialModel K A n).p := by
    rw [cg.fac, mv.fac, Category.assoc, (relativePolynomialModel K A n).fac, hg]
  haveI : ∀ x, ((lerayShriekAb mv.j mv.p).obj ((CurveTr.Dsh ℓ (Spec (.of B)) ⋙ Sp _ 0).obj x)).IsLE ((2 * 0 : ℕ) : ℤ) :=
    fun x => finiteFirst_isLE_first ℓ mv.j mv.p x
  have hTgr := vv_read ℓ hℓ A n v mv hmv (relativePolynomialModel K A n)
    (relativePolynomialModel_locallyProjective K A n) hg cg hcg hfacg hdD hdm hEu hS ν
  have hσ' := vv_mid hTgr hTg inferInstance inferInstance
  have hσ : IsIso ((RfShriek.higher (relativePolynomialModel K A n).j (relativePolynomialModel K A n).p (2 * n)).map
      ((qfTraceConst mv).app ((CurveTr.Lseq ℓ).obj ν) :
        (RfShriek.higher mv.j mv.p (2 * 0)).obj ((CurveTr.Dsh ℓ (Spec (.of B))).obj ν) ⟶
          (CurveTr.Dsh ℓ (Spec (.of (MvPolynomial (Fin n) A)))).obj ν)) := hσ'
  have hLv := vv_left (RfShriek.higher (relativePolynomialModel K A n).j (relativePolynomialModel K A n).p (2 * n)) (RfShriek.higher mv.j mv.p (2 * 0)) hq hl rfl hγ hδ hα
    hTh hσ
  exact vv_fin _ hTf inferInstance inferInstance hLv rfl

end WeilConjectures.Etale
end

end
