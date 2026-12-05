-- Prove2me | solution 1 for WeilConjectures.Etale.chartLineAt_fibre_transfer_literal
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-04T23:41:12.993536+00:00
-- url     : https://prove2.me/submissions/83cfd19c-d50f-4c03-a19c-49549e0bbac0

import Mathlib
import Definitions.hex_6b.hex_98.Def_WeilConjectures_Etale_ChartLineAtHeavy
import Theorems.hex_f0.hex_36.Thm_WeilConjectures_Etale_chartLineAt_fibre_native_read

set_option maxHeartbeats 400000

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.chartLineAt_fibre_transfer_literal`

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
open WeilConjectures.CurveTrace.Nonreduced

namespace WeilConjectures.Etale

local notation "𝔸¹[" K "]" => Spec (CommRingCat.of (@Polynomial K (@CommSemiring.toSemiring K (CommRing.toCommSemiring (α := K)))))

set_option backward.isDefEq.respectTransparency.types false in

private theorem rr_hR (ℓ : ℕ) [Fact ℓ.Prime] {K : Type} [Field K] [IsAlgClosed K]
    (hℓ : (ℓ : K) ≠ 0) {X : Scheme.{0}} [TopologicalSpace.NoetherianSpace X] {M P : Scheme.{0}}
    (i : X ⟶ M) [IsOpenImmersion i] (t : M ⟶ P) [IsOpenImmersion t]
    (r : M ⟶ 𝔸¹[K]) [IsFinite r] (pΓ : P ⟶ P1 K) [IsFinite pΓ]
    [Flat (i ≫ r)] [LocallyOfFinitePresentation (i ≫ r)] [LocallyQuasiFinite (i ≫ r)]
    [LocallyOfFiniteType (Spec.map (CommRingCat.ofHom (@algebraMap K K _ (@CommSemiring.toSemiring K (CommRing.toCommSemiring (α := K))) _)))]
    [IsLocallyNoetherian (𝔸¹[K])]
    (hr : LocallyProjective K r) (hc : LocallyProjective K (pΓ ≫ P1.π K)) (hπ : LocallyProjective K (P1.π K))
    (hfac : (i ≫ t) ≫ (pΓ ≫ P1.π K) = ((i ≫ r) ≫ P1.ιU K) ≫ P1.π K)
    (hd : ∀ s : Spec (.of K), topologicalKrullDim ↥((P1.ιU K ≫ P1.π K).base ⁻¹' {s}) ≤ 1)
    (he : ∀ y : 𝔸¹[K], topologicalKrullDim ↥((i ≫ r).base ⁻¹' {y}) ≤ 0)
    (hY : IsUnit (ℓ : Γ(𝔸¹[K], ⊤))) (hS : IsUnit (ℓ : Γ(Spec (.of K), ⊤)))
    {x : X ⟶ Spec (.of K)} (hu : (i ≫ r) ≫ (P1.ιU K ≫ P1.π K) = x)
    (fac : (i ≫ t) ≫ (pΓ ≫ P1.π K) = x) :
    chartLineAt ℓ hℓ K (i ≫ r : X ⟶ Spec (.of (Polynomial K))) (openFiniteModel (Y := Spec (.of (Polynomial K))) i r) hr hu (⟨P, i ≫ t, pΓ ≫ P1.π K, fac⟩ : Model x) hc =
      ((lerayNativeLevelsNatIso (Spec.map (CommRingCat.ofHom (@algebraMap K K _ (@CommSemiring.toSemiring K (CommRing.toCommSemiring (α := K))) _))) (i ≫ t) (pΓ ≫ P1.π K) (P1.ιU K)
        (P1.π K) i r hc hπ hr hfac 1 0 ℓ hd he hY hS).hom ≫ (Functor.associator _ _ _).inv ≫
          Functor.whiskerRight ((Functor.associator _ _ _).hom ≫
            Functor.whiskerLeft (CurveTr.Lseq ℓ) (qfTraceConst (openFiniteModel i r)))
            (RfShriek.higher (P1.ιU K) (P1.π K) (2 * 1)) ≫ (affineLineTop ℓ hℓ K).hom) :=
  rfl

set_option backward.isDefEq.respectTransparency.types false in

/-- Fibre reading of the line chart trace for the literal model -/
theorem _root_.solution (ℓ : ℕ) [Fact ℓ.Prime] {K : Type} [Field K] [IsAlgClosed K]
    (hℓ : (ℓ : K) ≠ 0) {X : Scheme.{0}} [TopologicalSpace.NoetherianSpace X] {x : X ⟶ Spec (.of K)}
    {P M : Scheme.{0}} (pΓ : P ⟶ P1 K) [IsFinite pΓ]
    (i : X ⟶ M) [IsOpenImmersion i] (t : M ⟶ P) [IsOpenImmersion t] (r : M ⟶ 𝔸¹[K]) [IsFinite r]
    (hA : IsPullback t r pΓ (P1.ιU K)) (fac : (i ≫ t) ≫ (pΓ ≫ P1.π K) = x)
    (hj : IsOpenImmersion (i ≫ t)) (hq : IsProper (pΓ ≫ P1.π K))
    (hc : LocallyProjective K ({ P := P, j := i ≫ t, p := pΓ ≫ P1.π K, open_j := hj, proper_p := hq, fac := fac } : Model x).p)
    [Flat (i ≫ r)] [LocallyOfFinitePresentation (i ≫ r)] [LocallyQuasiFinite (i ≫ r)]
    (hu : (i ≫ r) ≫ (P1.ιU K ≫ P1.π K) = x)
    (hΓ : ({ P := P, j := i ≫ t, p := pΓ ≫ P1.π K, open_j := hj, proper_p := hq, fac := fac } : Model x).j ≫ pΓ = (i ≫ r : X ⟶ Spec (.of (Polynomial K))) ≫ P1.ιU K)
    [Flat (({ P := P, j := i ≫ t, p := pΓ ≫ P1.π K, open_j := hj, proper_p := hq, fac := fac } : Model x).j ≫ pΓ)] [LocallyOfFinitePresentation (({ P := P, j := i ≫ t, p := pΓ ≫ P1.π K, open_j := hj, proper_p := hq, fac := fac } : Model x).j ≫ pΓ)]
    (hr : LocallyProjective K r) (ν : ℕ) (z : (compactH ({ P := P, j := i ≫ t, p := pΓ ≫ P1.π K, open_j := hj, proper_p := hq, fac := fac } : Model x).j 2).obj ((CurveTr.Dsh ℓ X).obj ν)) :
    (Scheme.pointSmallEtale (𝟙 (Spec (.of K)))).sheafFiber.map
        ((chartLineAt ℓ hℓ K (i ≫ r : X ⟶ Spec (.of (Polynomial K))) (openFiniteModel (Y := Spec (.of (Polynomial K))) i r) hr hu ({ P := P, j := i ≫ t, p := pΓ ≫ P1.π K, open_j := hj, proper_p := hq, fac := fac } : Model x) hc).app ν)
        (higherFibreClass ({ P := P, j := i ≫ t, p := pΓ ≫ P1.π K, open_j := hj, proper_p := hq, fac := fac } : Model x).p (𝟙 (Spec (.of K))) 2 _ z) =
      (Scheme.pointSmallEtale (𝟙 (Spec (.of K)))).sheafFiber.map
        ((affineLineTop ℓ hℓ K).hom.app ν)
        (higherFibreClass (P1.π K) (𝟙 (Spec (.of K))) 2 _
          (compactTransfer ({ P := P, j := i ≫ t, p := pΓ ≫ P1.π K, open_j := hj, proper_p := hq, fac := fac } : Model x).j pΓ
            ((shriek (P1.ιU K)).obj ((CurveTr.Dsh ℓ (Spec (.of (Polynomial K)))).obj ν))
            ((compactH ({ P := P, j := i ≫ t, p := pΓ ≫ P1.π K, open_j := hj, proper_p := hq, fac := fac } : Model x).j 2).map
              (chartCoeff (A := Spec (.of (Polynomial K))) (i ≫ r) (P1.ιU K) ({ P := P, j := i ≫ t, p := pΓ ≫ P1.π K, open_j := hj, proper_p := hq, fac := fac } : Model x).j pΓ hΓ
                ((CurveTr.Lseq ℓ).obj ν)) z))) := by
  obtain rfl : hj = IsOpenImmersion.comp i t := rfl
  obtain rfl : hq = WeilConjectures.P1Proper.Assembly.isProper_comp_π pΓ := rfl
  letI : LocallyOfFiniteType (Spec.map (CommRingCat.ofHom (@algebraMap K K _ (@CommSemiring.toSemiring K (CommRing.toCommSemiring (α := K))) _))) := by
    rw [HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)]
    exact RingHom.finiteType_algebraMap.mpr inferInstance
  letI : IsLocallyNoetherian (𝔸¹[K]) :=
    inferInstanceAs (IsLocallyNoetherian (𝔸¹[K]))
  have hπ : LocallyProjective K (P1.π K) := by
    simpa only [Iso.refl_hom, Category.comp_id] using
      WeilConjectures.TraceFormula.Glue.locallyProjective_P1_π_comp K K (Iso.refl (Spec (.of K)))
  haveI : SmoothOfRelativeDimension 1 (P1.ιU K ≫ P1.π K) := by
    simpa only [Nat.zero_add] using
      (inferInstance : SmoothOfRelativeDimension (0 + 1) (P1.ιU K ≫ P1.π K))
  have he (y : 𝔸¹[K]) : topologicalKrullDim ↥((i ≫ r).base ⁻¹' {y}) ≤ 0 := by
    have hdis := (i ≫ r).isDiscrete_preimage_singleton y
    have : DiscreteTopology ↥((i ≫ r).base ⁻¹' {y}) := isDiscrete_iff_discreteTopology.mp hdis
    exact topologicalKrullDim_zero_of_discreteTopology _
  have hd (s : Spec (.of K)) : topologicalKrullDim ↥((P1.ιU K ≫ P1.π K).base ⁻¹' {s}) ≤ 1 :=
    SmoothOfRelativeDimension.topologicalKrullDim_preimage_singleton_le (P1.ιU K ≫ P1.π K) 1 s
  have hfac : (i ≫ t) ≫ (pΓ ≫ P1.π K) = ((i ≫ r) ≫ P1.ιU K) ≫ P1.π K := by
    rw [fac, ← hu]; simp only [Category.assoc]
  have hY : IsUnit (ℓ : Γ(𝔸¹[K], ⊤)) :=
    isUnit_natCast (Spec.map (CommRingCat.ofHom (algebraMap K (Polynomial K))) ≫
      Spec.map (CommRingCat.ofHom (@algebraMap K K _ (@CommSemiring.toSemiring K (CommRing.toCommSemiring (α := K))) _))) ℓ hℓ
  have hS : IsUnit (ℓ : Γ(Spec (.of K), ⊤)) :=
    isUnit_natCast (Spec.map (CommRingCat.ofHom (@algebraMap K K _ (@CommSemiring.toSemiring K (CommRing.toCommSemiring (α := K))) _))) ℓ hℓ
  rw [rr_hR ℓ hℓ i t r pΓ hr hc hπ hfac hd he hY hS hu fac]
  have hk := (WeilConjectures.Etale.chartLineAt_fibre_native_read ℓ hℓ i t r pΓ hr hc hπ hfac hd he hY hS hA hΓ ν z)
  exact hk

end WeilConjectures.Etale
end

end
