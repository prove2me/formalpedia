-- Prove2me | solution 1 for WeilConjectures.Etale.relativeChartAt_one_etale_comp
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-05T07:47:32.826608+00:00
-- url     : https://prove2.me/submissions/94eefebb-23b4-4760-a9aa-2f40eef5783b

import Mathlib
import Theorems.hex_45.hex_26.Thm_WeilConjectures_Etale_etaleChart_square
import Theorems.hex_bc.hex_3b.Thm_WeilConjectures_Etale_finiteFirst_isLE_second
import Theorems.hex_77.hex_7e.Thm_WeilConjectures_Etale_finiteFirst_isLE_total
import Theorems.hex_a6.hex_d0.Thm_WeilConjectures_Etale_finiteFirst_levelDiagram
import Theorems.hex_73.hex_8f.Thm_WeilConjectures_Etale_finiteFirst_torsion_second
import Theorems.hex_26.hex_58.Thm_WeilConjectures_Etale_lerayNativeLevelsNatIso_eq_shriekCorner
import Theorems.hex_18.hex_16.Thm_WeilConjectures_Etale_lerayShriekCorner_crossNat
import Theorems.hex_4c.hex_72.Thm_WeilConjectures_Etale_relativeChartAt_comp_finite_corner

set_option maxHeartbeats 400000

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.relativeChartAt_one_etale_comp`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace WeilConjectures.TraceFormula.Glue

open WeilConjectures.ProjLine WeilConjectures.TraceFormula.Additivity WeilConjectures.TraceFormula.Proj

set_option backward.isDefEq.respectTransparency.types false

attribute [local instance] MvPolynomial.gradedAlgebra ULift.algebra'

theorem locallyProjective_of_isClosedImmersion (K : Type) [Field K] {X V : Scheme.{0}}
    (g : V ⟶ Spec (.of K)) [LocallyOfFiniteType g] (i : X ⟶ V) [IsClosedImmersion i] :
    LocallyProjective K i := by
  have h := ModEll.PNHc.locallyProjective_of_closed K g 0
    (i ≫ inv (pullback.snd (ProjSpace.π K 0) g))
  rwa [Category.assoc, IsIso.inv_hom_id, Category.comp_id] at h

end WeilConjectures.TraceFormula.Glue
end

end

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

private theorem vl_shape {D ℰ 𝒜 ℬ 𝒞 : Type*} [Category* D] [Category* ℰ] [Category* 𝒜] [Category* ℬ]
    [Category* 𝒞] (L : D ⥤ ℰ) (K₀ : ℰ ⥤ 𝒜) (Ra : 𝒜 ⥤ ℬ) (K₁ : ℰ ⥤ ℬ) (RC : ℬ ⥤ 𝒞) (Rc : 𝒜 ⥤ 𝒞)
    {H : D ⥤ 𝒞} (E : (L ⋙ K₀) ⋙ Rc ≅ (L ⋙ K₀) ⋙ Ra ⋙ RC) (q : K₀ ⋙ Ra ⟶ K₁) (T : (L ⋙ K₁) ⋙ RC ⟶ H)
    (x : D) :
    (E.hom ≫ (Functor.associator (L ⋙ K₀) Ra RC).inv ≫
        Functor.whiskerRight ((Functor.associator L K₀ Ra).hom ≫ Functor.whiskerLeft L q) RC ≫ T).app x =
      E.hom.app x ≫ RC.map (q.app (L.obj x)) ≫ T.app x := by
  simp

set_option backward.isDefEq.respectTransparency.types false in

private theorem vl_read (ℓ : ℕ) [Fact ℓ.Prime] {K : Type} [Field K] [IsAlgClosed K]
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
  exact vl_shape _ _ _ _ _ _ _ _ _ ν

private theorem vl_map_read {𝒜 ℬ : Type*} [Category* 𝒜] [Category* ℬ] {F F' : 𝒜 ⥤ ℬ} (hF : F = F')
    {a a' b : 𝒜} (ha : a = a') (f : a ⟶ b) (f' : a' ⟶ b) (hf : f = eqToHom ha ≫ f') :
    F.map f = eqToHom (by subst hF ha; rfl : F.obj a = F'.obj a') ≫ F'.map f' ≫
      eqToHom (by subst hF; rfl : F'.obj b = F.obj b) := by
  subst hF ha
  simp [hf]

private theorem vl_eq_pair {𝒞 : Type*} [Category* 𝒞] {a b : 𝒞} (p : a = b) (q : b = a) :
    eqToHom p ≫ eqToHom q = 𝟙 a := by
  simp

set_option backward.isDefEq.respectTransparency.types false in

private theorem vl_er_read (ℓ : ℕ) [Fact ℓ.Prime] {K : Type} [Field K] [IsAlgClosed K]
    (hℓ : (ℓ : K) ≠ 0) (A A' : Type) [CommRing A] [Algebra K A] [Algebra.FiniteType K A]
    [CommRing A'] [Algebra K A'] [Algebra.FiniteType K A'] (e : ℕ)
    (u : Spec (.of A') ⟶ Spec (.of A)) [Flat u] [LocallyOfFinitePresentation u] [LocallyQuasiFinite u]
    (m : Model u) [IsFinite m.p] (hm : LocallyProjective K m.p)
    (C' : Model (Spec.map (CommRingCat.ofHom (algebraMap A' (MvPolynomial (Fin e) A')))))
    (hC' : LocallyProjective K C'.p)
    {f : Spec (.of (MvPolynomial (Fin e) A')) ⟶ Spec (.of A)}
    (hf : Spec.map (CommRingCat.ofHom (algebraMap A' (MvPolynomial (Fin e) A'))) ≫ u = f)
    (c : Model f) (hc : LocallyProjective K c.p)
    [TopologicalSpace.NoetherianSpace (Spec (.of (MvPolynomial (Fin e) A')))]
    [IsLocallyNoetherian (Spec (.of A))] [IsLocallyNoetherian (Spec (.of A'))]
    [LocallyOfFiniteType (c.p ≫ Spec.map (CommRingCat.ofHom (algebraMap K A)))]
    [LocallyOfFiniteType (m.p ≫ Spec.map (CommRingCat.ofHom (algebraMap K A)))]
    (hfac : c.j ≫ c.p = ((C'.j ≫ C'.p) ≫ m.j) ≫ m.p)
    (hdm : ∀ s : Spec (.of A), topologicalKrullDim ↥((m.j ≫ m.p).base ⁻¹' {s}) ≤ (0 : ℕ))
    (hdC : ∀ y : Spec (.of A'), topologicalKrullDim ↥((C'.j ≫ C'.p).base ⁻¹' {y}) ≤ e)
    (hY : IsUnit (ℓ : Γ(Spec (.of A'), ⊤))) (hS : IsUnit (ℓ : Γ(Spec (.of A), ⊤)))
    [∀ x, ((lerayShriekAb C'.j C'.p).obj
      ((CurveTr.Dsh ℓ (Spec (.of (MvPolynomial (Fin e) A'))) ⋙ Sp _ 0).obj x)).IsLE ((2 * e : ℕ) : ℤ)]
    (ν : ℕ) :
    (etaleChartAt ℓ hℓ A A' e u m hm C' hC' hf c hc).app ν =
      eqToHom (by rw [Nat.zero_add] :
          (CurveTr.Dsh ℓ (Spec (.of (MvPolynomial (Fin e) A'))) ⋙ higher c (2 * e)).obj ν =
            (CurveTr.Dsh ℓ (Spec (.of (MvPolynomial (Fin e) A'))) ⋙ RfShriek.higher c.j c.p (2 * (0 + e))).obj ν) ≫
        (lerayShriekCorner (Spec.map (CommRingCat.ofHom (algebraMap K A))) c.j c.p m.j m.p C'.j C'.p hc hm hC'
          hfac 0 e ℓ hdm hS (CurveTr.Dsh ℓ (Spec (.of (MvPolynomial (Fin e) A'))))
          (constantLevelComplex_isLevel ℓ _)
          (fun x b => constantLevelShriek_isPrimary ℓ C'.j C'.p x b)).hom.app ν ≫
        (RfShriek.higher m.j m.p (2 * 0)).map ((relativeAffineSpaceTop ℓ hℓ A' e C' hC').hom.app ν) ≫
        ((qfTraceConst m).app ((CurveTr.Lseq ℓ).obj ν) :
          (RfShriek.higher m.j m.p (2 * 0)).obj ((CurveTr.Dsh ℓ (Spec (.of A'))).obj ν) ⟶
            (CurveTr.Dsh ℓ (Spec (.of A))).obj ν) := by
  have h1 : etaleChartAt ℓ hℓ A A' e u m hm C' hC' hf c hc =
      eqToHom (by rw [Nat.zero_add]) ≫
        ((lerayNativeLevelsNatIso (Spec.map (CommRingCat.ofHom (algebraMap K A))) c.j c.p m.j m.p C'.j C'.p
            hc hm hC' hfac 0 e ℓ hdm hdC hY hS :
            CurveTr.Dsh ℓ (Spec (.of (MvPolynomial (Fin e) A'))) ⋙ RfShriek.higher c.j c.p (2 * (0 + e)) ≅
              CurveTr.Dsh ℓ (Spec (.of (MvPolynomial (Fin e) A'))) ⋙ higher C' (2 * e) ⋙ higher m (2 * 0)).hom ≫
          (Functor.associator _ _ _).inv ≫
          Functor.whiskerRight (relativeAffineSpaceTop ℓ hℓ A' e C' hC').hom (higher m (2 * 0)) ≫
          (Functor.associator _ _ _).hom ≫ Functor.whiskerLeft (CurveTr.Lseq ℓ) (qfTraceConst m)) := rfl
  rw [h1, lerayNativeLevelsNatIso_eq_shriekCorner]
  simp only [NatTrans.comp_app, eqToHom_app, Functor.associator_inv_app, Functor.associator_hom_app,
    Functor.whiskerRight_app, Functor.whiskerLeft_app, Category.id_comp]

private theorem vl_chase {𝒮 𝒴 : Type*} [Category* 𝒮] [Category* 𝒴] (Rm : 𝒴 ⥤ 𝒮)
    {x0 x1 x1' n0 n0' t : 𝒮} {y0 y1 y2 y3 : 𝒴}
    {F : x0 ⟶ x1} {R1σ : x1 ⟶ n0} {ea : x1 ⟶ x1'} {R1σ' : x1' ⟶ n0'} {eb : n0' ⟶ n0} {e0 : n0 ⟶ n0'}
    {Cor2 : n0' ⟶ Rm.obj y2} {Top : y2 ⟶ y3} {σv : Rm.obj y3 ⟶ t}
    {Cor2G : x1' ⟶ Rm.obj y1} {RCσ : y1 ⟶ y2} {CorB : y0 ⟶ y1}
    {T : x0 ⟶ t} {TE : n0 ⟶ t} {TB : y0 ⟶ y3}
    (h13 : F ≫ R1σ ≫ TE = T) (hER : TE = e0 ≫ Cor2 ≫ Rm.map Top ≫ σv)
    (hread : R1σ = ea ≫ R1σ' ≫ eb) (hpair : eb ≫ e0 = 𝟙 _)
    (hx : R1σ' ≫ Cor2 = Cor2G ≫ Rm.map RCσ) (hB : TB = CorB ≫ RCσ ≫ Top)
    (hF : IsIso F) (hea : IsIso ea) (hC2 : IsIso Cor2G) (hCB : IsIso CorB) :
    ∃ α : x0 ⟶ Rm.obj y0, IsIso α ∧ T = α ≫ Rm.map TB ≫ σv := by
  refine ⟨F ≫ ea ≫ Cor2G ≫ Rm.map (inv CorB), inferInstance, ?_⟩
  subst hER hread hB
  rw [← h13]
  simp only [Category.assoc, Functor.map_comp]
  rw [reassoc_of% hpair, reassoc_of% hx, ← Rm.map_comp_assoc (inv CorB) CorB, IsIso.inv_hom_id, Rm.map_id,
    Category.id_comp]

set_option backward.isDefEq.respectTransparency.types false in

/-- The square (2.9.3) in isomorphism form, for a line over an étale base change -/
theorem _root_.solution (ℓ : ℕ) [Fact ℓ.Prime] {K : Type} [Field K] [IsAlgClosed K]
    (hℓ : (ℓ : K) ≠ 0) {E B : Type} [CommRing E] [Algebra K E] [Algebra.FiniteType K E]
    [CommRing B] [Algebra K B] [Algebra.FiniteType K B] (ψ : E →ₐ[K] B)
    (v : Spec (.of B) ⟶ Spec (.of E)) (hψ : Spec.map (CommRingCat.ofHom ψ.toRingHom) = v) (hve : Etale v)
    [Flat v] [LocallyOfFinitePresentation v] [LocallyQuasiFinite v]
    (v' : Spec (.of (MvPolynomial (Fin 1) B)) ⟶ Spec (.of (MvPolynomial (Fin 1) E)))
    (hψ' : Spec.map (CommRingCat.ofHom (MvPolynomial.map (σ := Fin 1) ψ.toRingHom)) = v')
    [Flat v'] [LocallyOfFinitePresentation v'] [LocallyQuasiFinite v']
    [TopologicalSpace.NoetherianSpace (Spec (.of (MvPolynomial (Fin 1) B)))]
    (m' : Model v') [IsFinite m'.p] (hm' : LocallyProjective K m'.p)
    (CE : Model (Spec.map (CommRingCat.ofHom (algebraMap E (MvPolynomial (Fin 1) E)))))
    (hCE : LocallyProjective K CE.p)
    (mv : Model v) [IsFinite mv.p] (hmv : LocallyProjective K mv.p)
    (CB : Model (Spec.map (CommRingCat.ofHom (algebraMap B (MvPolynomial (Fin 1) B)))))
    (hCB : LocallyProjective K CB.p)
    {vPC : CB.P ⟶ CE.P} (hJC : IsPullback v' CB.j CE.j vPC) (hPC : IsPullback vPC CB.p CE.p v)
    {f₁ : Spec (.of (MvPolynomial (Fin 1) B)) ⟶ Spec (.of E)}
    (hf₁ : v' ≫ Spec.map (CommRingCat.ofHom (algebraMap E (MvPolynomial (Fin 1) E))) = f₁)
    (hf₁' : Spec.map (CommRingCat.ofHom (algebraMap B (MvPolynomial (Fin 1) B))) ≫ v = f₁)
    (c₁ : Model f₁) (hc₁ : LocallyProjective K c₁.p)
    {U : Scheme.{0}} [TopologicalSpace.NoetherianSpace U]
    (ch : U ⟶ Spec (.of (MvPolynomial (Fin 1) B))) [Flat ch] [LocallyOfFinitePresentation ch]
    [LocallyQuasiFinite ch] (ah : Model ch) [IsFinite ah.p] (hah : LocallyProjective K ah.p)
    {h : U ⟶ Spec (.of B)} (hh : ch ≫ Spec.map (CommRingCat.ofHom (algebraMap B (MvPolynomial (Fin 1) B))) = h)
    (chm : Model h) (hchm : LocallyProjective K chm.p)
    (cE : U ⟶ Spec (.of (MvPolynomial (Fin 1) E))) [Flat cE] [LocallyOfFinitePresentation cE]
    [LocallyQuasiFinite cE] (hcE : ch ≫ v' = cE) (aE : Model cE) [IsFinite aE.p] (haE : LocallyProjective K aE.p)
    {fE : U ⟶ Spec (.of E)} (hfE : cE ≫ Spec.map (CommRingCat.ofHom (algebraMap E (MvPolynomial (Fin 1) E))) = fE)
    (cEm : Model fE) (hcEm : LocallyProjective K cEm.p) (ν : ℕ) :
    ∃ α : (CurveTr.Dsh ℓ U ⋙ higher cEm (2 * 1)).obj ν ⟶
        (RfShriek.higher mv.j mv.p (2 * 0)).obj ((CurveTr.Dsh ℓ U ⋙ higher chm (2 * 1)).obj ν),
      IsIso α ∧
        (relativeChartAt ℓ hℓ E 1 cE aE haE CE hCE hfE cEm hcEm).app ν =
          α ≫ (RfShriek.higher mv.j mv.p (2 * 0)).map
              ((relativeChartAt ℓ hℓ B 1 ch ah hah CB hCB hh chm hchm).app ν) ≫
            ((qfTraceConst mv).app ((CurveTr.Lseq ℓ).obj ν) :
              (RfShriek.higher mv.j mv.p (2 * 0)).obj ((CurveTr.Dsh ℓ (Spec (.of B))).obj ν) ⟶
                (CurveTr.Dsh ℓ (Spec (.of E))).obj ν) := by

  haveI : IsNoetherianRing E := Algebra.FiniteType.isNoetherianRing K E
  haveI : IsNoetherianRing B := Algebra.FiniteType.isNoetherianRing K B
  haveI : IsLocallyNoetherian (Spec (.of E)) := inferInstance
  haveI : IsLocallyNoetherian (Spec (.of B)) := inferInstance
  haveI : IsLocallyNoetherian (Spec (.of (MvPolynomial (Fin 1) B))) := inferInstance
  haveI : LocallyOfFiniteType (Spec.map (CommRingCat.ofHom (algebraMap K E))) := by
    rw [HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)]
    exact RingHom.finiteType_algebraMap.mpr inferInstance
  haveI : LocallyOfFiniteType (Spec.map (CommRingCat.ofHom (algebraMap K B))) := by
    rw [HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)]
    exact RingHom.finiteType_algebraMap.mpr inferInstance
  haveI : LocallyOfFiniteType (Spec.map (CommRingCat.ofHom (algebraMap B (MvPolynomial (Fin 1) B)))) := by
    rw [HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)]
    exact RingHom.finiteType_algebraMap.mpr inferInstance
  have hSE : IsUnit (ℓ : Γ(Spec (.of E), ⊤)) :=
    isUnit_natCast (Spec.map (CommRingCat.ofHom (algebraMap K E))) ℓ hℓ
  have hSB : IsUnit (ℓ : Γ(Spec (.of B), ⊤)) :=
    isUnit_natCast (Spec.map (CommRingCat.ofHom (algebraMap K B))) ℓ hℓ
  have hYB : IsUnit (ℓ : Γ(Spec (.of (MvPolynomial (Fin 1) B)), ⊤)) :=
    isUnit_natCast (Spec.map (CommRingCat.ofHom (algebraMap B (MvPolynomial (Fin 1) B))) ≫
      Spec.map (CommRingCat.ofHom (algebraMap K B))) ℓ hℓ
  have hY1 : LocallyProjective K (𝟙 (Spec (.of (MvPolynomial (Fin 1) B)))) :=
    WeilConjectures.TraceFormula.Glue.locallyProjective_of_isClosedImmersion K
      (Spec.map (CommRingCat.ofHom (algebraMap B (MvPolynomial (Fin 1) B))) ≫
        Spec.map (CommRingCat.ofHom (algebraMap K B))) (𝟙 _)

  haveI : SmoothOfRelativeDimension 1 (CB.j ≫ CB.p) := CB.fac.symm ▸ relativePolynomial_smooth B 1
  have hdC (y : Spec (.of B)) : topologicalKrullDim ↥((CB.j ≫ CB.p).base ⁻¹' {y}) ≤ (1 : ℕ) :=
    SmoothOfRelativeDimension.topologicalKrullDim_preimage_singleton_le (CB.j ≫ CB.p) 1 y
  haveI : SmoothOfRelativeDimension 1 (Spec.map (CommRingCat.ofHom (algebraMap B (MvPolynomial (Fin 1) B)))) :=
    relativePolynomial_smooth B 1
  haveI : SmoothOfRelativeDimension 1 f₁ :=
    hf₁' ▸ (inferInstance : SmoothOfRelativeDimension (1 + 0)
      (Spec.map (CommRingCat.ofHom (algebraMap B (MvPolynomial (Fin 1) B))) ≫ v))
  have hdf (s : Spec (.of E)) : topologicalKrullDim ↥(f₁.base ⁻¹' {s}) ≤ (1 : ℕ) :=
    SmoothOfRelativeDimension.topologicalKrullDim_preimage_singleton_le f₁ 1 s
  have hdm (s : Spec (.of E)) : topologicalKrullDim ↥((mv.j ≫ mv.p).base ⁻¹' {s}) ≤ (0 : ℕ) := by
    have hfin : LocallyQuasiFinite (mv.j ≫ mv.p) := mv.fac.symm ▸ inferInstanceAs (LocallyQuasiFinite v)
    have hdis := (mv.j ≫ mv.p).isDiscrete_preimage_singleton s
    have : DiscreteTopology ↥((mv.j ≫ mv.p).base ⁻¹' {s}) := isDiscrete_iff_discreteTopology.mp hdis
    exact topologicalKrullDim_zero_of_discreteTopology _
  have hda (y : Spec (.of (MvPolynomial (Fin 1) B))) :
      topologicalKrullDim ↥((ah.j ≫ ah.p).base ⁻¹' {y}) ≤ (0 : ℕ) := by
    have hfin : LocallyQuasiFinite (ah.j ≫ ah.p) := ah.fac.symm ▸ inferInstanceAs (LocallyQuasiFinite ch)
    have hdis := (ah.j ≫ ah.p).isDiscrete_preimage_singleton y
    have : DiscreteTopology ↥((ah.j ≫ ah.p).base ⁻¹' {y}) := isDiscrete_iff_discreteTopology.mp hdis
    exact topologicalKrullDim_zero_of_discreteTopology _

  have hfacX : c₁.j ≫ c₁.p = ((CB.j ≫ CB.p) ≫ mv.j) ≫ mv.p := by
    rw [c₁.fac, CB.fac, Category.assoc, mv.fac, hf₁']
  have hfacB : chm.j ≫ chm.p = ((ah.j ≫ ah.p) ≫ CB.j) ≫ CB.p := by
    rw [chm.fac, ah.fac, Category.assoc, CB.fac, hh]
  have hfE' : ch ≫ f₁ = fE := by rw [← hf₁, ← Category.assoc, hcE, hfE]

  haveI iCB : ∀ x, ((lerayShriekAb CB.j CB.p).obj
      ((CurveTr.Dsh ℓ (Spec (.of (MvPolynomial (Fin 1) B))) ⋙ Sp _ 0).obj x)).IsLE ((2 * 1 : ℕ) : ℤ) :=
    fun x => finiteFirst_isLE_total ℓ (Spec.map (CommRingCat.ofHom (algebraMap K B))) (𝟙 _) (𝟙 _) CB.j CB.p CB.j CB.p
      hY1 hCB hCB (by simp) 1 hdC hSB x
  haveI iah : ∀ x, ((lerayShriekAb ah.j ah.p).obj ((CurveTr.Dsh ℓ U ⋙ Sp _ 0).obj x)).IsLE ((2 * 0 : ℕ) : ℤ) :=
    fun x => finiteFirst_isLE_first ℓ ah.j ah.p x
  haveI iCB2 : ∀ x, ((lerayShriekAb CB.j CB.p).obj
      (((CurveTr.Dsh ℓ U ⋙ RfShriek.higher ah.j ah.p (2 * 0)) ⋙ Sp _ 0).obj x)).IsLE ((2 * 1 : ℕ) : ℤ) :=
    fun x => finiteFirst_isLE_second ℓ ah.j ah.p CB.j CB.p hCB 1 hdC hSB x

  have h13 := relativeChartAt_comp_finite_corner ℓ hℓ E 1 ch ah hah c₁ hc₁ hdf hfE' cEm hcEm ν v' hf₁ m' hm' CE hCE
    cE hcE hfE aE haE

  have h4 := etaleChart_square ℓ hℓ ψ 1 v hψ hve v' hψ' m' hm' CE hCE mv hmv CB hCB hJC hPC hf₁ hf₁' c₁ hc₁
  have hER := (NatTrans.congr_app h4 ν).trans
    (vl_er_read ℓ hℓ E B 1 v mv hmv CB hCB hf₁' c₁ hc₁ hfacX hdm hdC hSB hSE ν)

  have hB := vl_read ℓ hℓ B 1 ch ah hah CB hCB hh chm hchm hfacB hdC hda hYB hSB ν

  have hread := vl_map_read (F := RfShriek.higher c₁.j c₁.p (2 * 1)) (F' := RfShriek.higher c₁.j c₁.p (2 * (0 + 1)))
    (by rw [Nat.zero_add]) (a' := (CurveTr.Dsh ℓ U ⋙ RfShriek.higher ah.j ah.p (2 * 0)).obj ν) rfl
    ((qfTraceConst ah).app ((CurveTr.Lseq ℓ).obj ν) :
      (RfShriek.higher ah.j ah.p (2 * 0)).obj ((CurveTr.Dsh ℓ U).obj ν) ⟶
        (CurveTr.Dsh ℓ (Spec (.of (MvPolynomial (Fin 1) B)))).obj ν)
    ((qfTraceConst ah).app ((CurveTr.Lseq ℓ).obj ν) :
      (RfShriek.higher ah.j ah.p (2 * 0)).obj ((CurveTr.Dsh ℓ U).obj ν) ⟶
        (CurveTr.Dsh ℓ (Spec (.of (MvPolynomial (Fin 1) B)))).obj ν) (by simp)

  have hx := lerayShriekCorner_crossNat (Spec.map (CommRingCat.ofHom (algebraMap K E))) c₁.j c₁.p mv.j mv.p CB.j CB.p
    hc₁ hmv hCB hfacX 0 1 ℓ hdm hSE
    (CurveTr.Dsh ℓ U ⋙ RfShriek.higher ah.j ah.p (2 * 0)) (finiteFirst_levelDiagram ℓ ah.j ah.p)
    (fun x b => finiteFirst_torsion_second ℓ (Spec.map (CommRingCat.ofHom (algebraMap K B))) ah.j ah.p CB.j CB.p
      chm.j chm.p hah hCB hchm hfacB x b)
    (CurveTr.Dsh ℓ (Spec (.of (MvPolynomial (Fin 1) B)))) (constantLevelComplex_isLevel ℓ _)
    (fun x b => constantLevelShriek_isPrimary ℓ CB.j CB.p x b) (x₁ := ν) (x₂ := ν)
    ((qfTraceConst ah).app ((CurveTr.Lseq ℓ).obj ν) :
      (RfShriek.higher ah.j ah.p (2 * 0)).obj ((CurveTr.Dsh ℓ U).obj ν) ⟶
        (CurveTr.Dsh ℓ (Spec (.of (MvPolynomial (Fin 1) B)))).obj ν)
  have key := vl_chase (RfShriek.higher mv.j mv.p (2 * 0)) h13 hER hread (vl_eq_pair _ _) hx hB
    inferInstance inferInstance inferInstance inferInstance
  dsimp only [id, Nat.add_zero, Nat.mul_zero, Functor.comp_obj, higher] at key ⊢
  exact key

end WeilConjectures.Etale
end

end
