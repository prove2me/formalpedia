-- Prove2me | solution 1 for WeilConjectures.Etale.chartTrace_fibre_curveTrace_base
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-05T00:05:29.925892+00:00
-- url     : https://prove2.me/submissions/0b985a40-8a5c-4209-981c-8699c8b3b90b

import Mathlib
import Theorems.hex_42.hex_be.Thm_WeilConjectures_PoincareDuality_TraceFK_curveGlobalFiniteCorner_relativeTrace
import Theorems.hex_20.hex_14.Thm_WeilConjectures_Etale_affineLineChartTrace_eq_native
import Theorems.hex_e0.hex_26.Thm_WeilConjectures_Etale_compactTransfer_fibreClass_eq_cornerStalk
import Theorems.hex_e7.hex_71.Thm_WeilConjectures_Etale_nativeReading_fibre_transfer_base

set_option maxHeartbeats 400000

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.chartTrace_fibre_curveTrace_base`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false
set_option Elab.async false

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale WeilConjectures.ProjLine
open WeilConjectures.TraceFormula.Additivity (LocallyProjective)
open WeilConjectures.PoincareDuality WeilConjectures.PoincareDuality.TraceFK
open WeilConjectures.CurveTrace.Nonreduced
open WeilConjectures.HigherDirectImage.Sp (constGerm)
open WeilConjectures.HigherDirectImage.Curve
open WeilConjectures.CurveTrace.ParallelComponents.Pasting (shriekCartesianIso)

local notation "𝔸¹[" A "]" => Spec (CommRingCat.of (Polynomial A))

private theorem vl_abs {𝒞 𝒟 : Type*} [Category* 𝒞] [Category* 𝒟] (F : 𝒟 ⥤ Ab.{1}) {G G₁ G₂ H J : 𝒞 ⥤ 𝒟}
    (L₀ : G ⟶ G₁) (As : G₁ ⟶ G₂) (Wr : G₂ ⟶ H) (Tp : H ⟶ J) (ν : 𝒞) {Y Z : 𝒟} (ACT : G.obj ν ⟶ Z) (a : G.obj ν ⟶ Y) (b : Y ⟶ H.obj ν)
    (c : H.obj ν ⟶ Z) (hk : ACT = a ≫ b ≫ c) (hN : (L₀ ≫ As ≫ Wr).app ν = a ≫ b) (x : ToType (F.obj (G.obj ν)))
    (cs : ToType (F.obj (H.obj ν))) (g : ToType (F.obj Z))
    (h1 : F.map ((L₀ ≫ As ≫ Wr ≫ Tp).app ν) x = F.map (Tp.app ν) cs) [IsIso (Tp.app ν)]
    (h2 : F.map c cs = g) : F.map ACT x = g := by
  have hA : L₀ ≫ As ≫ Wr ≫ Tp = (L₀ ≫ As ≫ Wr) ≫ Tp := by simp only [Category.assoc]
  rw [hA, NatTrans.comp_app, F.map_comp, ConcreteCategory.comp_apply] at h1
  have h3 := (ConcreteCategory.bijective_of_isIso (F.map (Tp.app ν))).1 h1
  rw [hk, ← Category.assoc, ← hN, F.map_comp, ConcreteCategory.comp_apply, h3, h2]

set_option backward.isDefEq.respectTransparency.types false in
open WeilConjectures WeilConjectures.Etale in

/-- The chart trace on a fibre class is the curve trace of the restricted class -/
theorem _root_.solution (ℓ : ℕ) [Fact ℓ.Prime] {K : Type} [Field K] [IsAlgClosed K] {A : Type} [CommRing A] [Algebra K A] [Algebra.FiniteType K A]
    (hℓ : (ℓ : K) ≠ 0) {X : Scheme.{0}} [TopologicalSpace.NoetherianSpace X] {M P : Scheme.{0}}
    (i : X ⟶ M) [IsOpenImmersion i] (t : M ⟶ P) [IsOpenImmersion t]
    (r : M ⟶ 𝔸¹[A]) [IsFinite r] (pΓ : P ⟶ P1 A) [IsFinite pΓ]
    [Flat (i ≫ r)] [LocallyOfFinitePresentation (i ≫ r)] [LocallyQuasiFinite (i ≫ r)]
    [LocallyOfFiniteType ((pΓ ≫ P1.π A) ≫ Spec.map (CommRingCat.ofHom (algebraMap K A)))]
    [LocallyOfFiniteType (P1.π A ≫ Spec.map (CommRingCat.ofHom (algebraMap K A)))]
    [IsLocallyNoetherian (Spec (.of A))] [IsLocallyNoetherian (𝔸¹[A])]
    (hpP : LocallyProjective K pΓ) (hr : LocallyProjective K r) (hc : LocallyProjective K (pΓ ≫ P1.π A)) (hπ : LocallyProjective K (P1.π A))
    (hfac : (i ≫ t) ≫ (pΓ ≫ P1.π A) = ((i ≫ r) ≫ P1.ιU A) ≫ P1.π A)
    (hd : ∀ s' : Spec (.of A), topologicalKrullDim ↥((P1.ιU A ≫ P1.π A).base ⁻¹' {s'}) ≤ 1)
    (he : ∀ y : 𝔸¹[A], topologicalKrullDim ↥((i ≫ r).base ⁻¹' {y}) ≤ 0)
    (hY : IsUnit (ℓ : Γ(𝔸¹[A], ⊤))) (hS : IsUnit (ℓ : Γ(Spec (.of A), ⊤)))
    (hA : IsPullback t r pΓ (P1.ιU A))
    [Flat ((i ≫ t) ≫ pΓ)] [LocallyOfFinitePresentation ((i ≫ t) ≫ pΓ)]
    (hΓ : (i ≫ t) ≫ pΓ = (i ≫ r) ≫ P1.ιU A) {Ω : Type} [Field Ω] [IsAlgClosed Ω] (ρ : A →+* Ω)
    {v : P1 Ω ⟶ P1 A} (hv : IsPullback v (P1.π Ω) (P1.π A) (Spec.map (CommRingCat.ofHom ρ)))
    {U' P' : Scheme.{0}} (j' : U' ⟶ P') (p' : P' ⟶ P1 Ω) [IsOpenImmersion j'] [IsFinite p']
    {iF : P' ⟶ P} {uF : U' ⟶ X} (hJ : IsPullback uF j' (i ≫ t) iF) (hP : IsPullback iF p' pΓ v)
    [Flat (j' ≫ p')] [LocallyOfFinitePresentation (j' ≫ p')]
    [IsIntegral (P1 Ω)] [IsProper (P1.π Ω)] [SmoothOfRelativeDimension 1 (P1.π Ω)]
    (fac : (i ≫ t) ≫ (pΓ ≫ P1.π A) = (i ≫ r) ≫ Spec.map (CommRingCat.ofHom (Polynomial.C : A →+* Polynomial A)))
    (ν : ℕ) [NeZero (ℓ ^ (ν + 1))] (hmΩ : ((ℓ ^ (ν + 1) : ℕ) : Ω) ≠ 0)
    {ζ : A} (hζ : ζ ^ (ℓ ^ (ν + 1)) = 1) (hu : ∀ k : ℕ, 0 < k → k < ℓ ^ (ν + 1) → IsUnit (ζ ^ k - 1))
    (z : (compactH (i ≫ t) 2).obj ((CurveTr.Dsh ℓ X).obj ν)) :
    (Scheme.pointSmallEtale (𝟙 (Spec (.of Ω)) ≫ Spec.map (CommRingCat.ofHom ρ))).sheafFiber.map
        (affineLineChartTrace ℓ K hℓ A (i ≫ r) (openFiniteModel i r) ({ P := P, j := i ≫ t, p := pΓ ≫ P1.π A, fac := fac } : Model ((i ≫ r) ≫ Spec.map (CommRingCat.ofHom (Polynomial.C : A →+* Polynomial A)))) hc ν hζ hu)
        (higherFibreClass (pΓ ≫ P1.π A) (𝟙 (Spec (.of Ω)) ≫ Spec.map (CommRingCat.ofHom ρ)) 2 _ z) =
      constGerm (𝟙 (Spec (.of Ω)) ≫ Spec.map (CommRingCat.ofHom ρ)) (ZN.{0} (ℓ ^ (ν + 1)))
        ⟨chartCurveTraceValue j' p' (P1.π Ω) (ℓ ^ (ν + 1)) hmΩ (isPrimitiveRoot_map (ℓ ^ (ν + 1)) hζ hu ρ)
          (Sheaf.H.map ((shriekCartesianIso (i ≫ t) iF uF j' hJ).hom.app (constZN X (ℓ ^ (ν + 1))) ≫
              (shriek j').map (constIso uF (ZN.{0} (ℓ ^ (ν + 1)))).hom) 2
            (pullbackCoeff iF ((smallEtalePullbackPushforwardAdjunction iF).unit.app
              ((shriek (i ≫ t)).obj (constZN X (ℓ ^ (ν + 1))))) 2 z))⟩ := by
  have hm : IsUnit ((ℓ ^ (ν + 1) : ℕ) : Γ(P1 A, ⊤)) :=
    isUnit_natCast (P1.π A ≫ Spec.map (CommRingCat.ofHom (algebraMap K A))) _
      (natCast_pow_ne_zero ℓ hℓ (ν + 1))
  have hmA : IsUnit ((ℓ ^ (ν + 1) : ℕ) : A) := by
    simpa only [map_natCast] using
      (isUnit_iff_ne_zero.2 (natCast_pow_ne_zero ℓ hℓ (ν + 1))).map (algebraMap K A)
  letI : LocallyOfFiniteType (Spec.map (CommRingCat.ofHom (algebraMap K A))) := by
    rw [HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)]
    exact RingHom.finiteType_algebraMap.mpr inferInstance
  letI : LocallyOfFiniteType ((pΓ ≫ P1.π A) ≫ Spec.map (CommRingCat.ofHom (algebraMap K A))) :=
    locallyOfFiniteType_comp _ _
  letI : LocallyOfFiniteType (P1.π A ≫ Spec.map (CommRingCat.ofHom (algebraMap K A))) :=
    locallyOfFiniteType_comp _ _
  have hk := WeilConjectures.Etale.affineLineChartTrace_eq_native ℓ hℓ i t r pΓ hr hc hπ hfac hd he hY hS fac ν hζ hu
  have h1 := WeilConjectures.Etale.nativeReading_fibre_transfer_base ℓ hℓ i t r pΓ hpP hr hc hπ hfac hd he hY hS
    hA hΓ (𝟙 (Spec (.of Ω)) ≫ Spec.map (CommRingCat.ofHom ρ)) ν z
  have h3 := WeilConjectures.Etale.compactTransfer_fibreClass_eq_cornerStalk ℓ ρ (i ≫ t) pΓ (i ≫ r) hΓ ν z
  have h2 := curveGlobalFiniteCorner_relativeTrace K ρ hv (i ≫ t) pΓ j' p' hJ hP (ℓ ^ (ν + 1)) hζ hu hm hmA hmΩ z
  rw [h3] at h1
  refine vl_abs _ _ _ _ _ ν _ _ _ _ hk rfl _ _ _ h1 ?_
  exact h2
end

end
