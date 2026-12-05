-- Prove2me | Definitions.hex_4a.hex_a6.Def_WeilConjectures_TraceFormula_FinitenessRadGenAssembly
-- name    : WeilConjectures_TraceFormula_FinitenessRadGenAssembly
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T21:34:16.818195+00:00
-- url     : https://prove2.me/theorems/4aa6812e-44a1-566d-bd5b-b71a38644b22
-- title:
--   Charts of the normalized cover and its boundary
-- statement:
--   - `exists_smoothOfRelDim_of_chart`, `exists_etale_of_chart`: standard smooth (resp. étale) localizations of an affine chart give open neighbourhoods on which the structure map is smooth of relative dimension 1 (resp. étale).
--   - `isEtaleAt_of_formallyEtale_localization`: étaleness at primes from formal étaleness over the fraction field.
--   - `genBoundary g`: the radical of $g$ in $K'[X]\otimes N$; `boundaryB`, `ZB`, `iZB`: the complement of the cover in `XB` and its reduced closed subscheme (`range_iZB`).
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_68.hex_81.Def_WeilConjectures_TraceFormula_FinitenessDevissageMain
import Definitions.hex_c1.hex_5b.Def_WeilConjectures_TraceFormula_FinitenessRadGenSpread

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Charts of the normalized cover and its boundary -/

noncomputable section

open Polynomial CategoryTheory CategoryTheory.Limits AlgebraicGeometry TensorProduct

namespace WeilConjectures.TraceFormula.Finiteness

open WeilConjectures.Etale WeilConjectures.ProjLine

set_option backward.isDefEq.respectTransparency.types false

theorem exists_smoothOfRelDim_of_chart {X : Scheme.{0}} {B' N : Type} [CommRing B'] [CommRing N]
    [Algebra B' N] (h : X ⟶ Spec (.of B')) (ι : Spec (.of N) ⟶ X) [IsOpenImmersion ι]
    (hι : ι ≫ h = Spec.map (CommRingCat.ofHom (algebraMap B' N))) (y : Spec (.of N)) (r : N)
    (hr : r ∉ y.asIdeal)
    (H : Algebra.IsStandardSmoothOfRelativeDimension 1 B' (Localization.Away r)) :
    ∃ V : X.Opens, ι y ∈ V ∧ SmoothOfRelativeDimension 1 (V.ι ≫ h) := by
  let l := Spec.map (CommRingCat.ofHom (algebraMap N (Localization.Away r)))
  refine ⟨(l ≫ ι).opensRange, ?_, ?_⟩
  · have hy : y ∈ Set.range l := by
      rw [show Set.range l = (PrimeSpectrum.basicOpen r : Set (PrimeSpectrum N)) from
        PrimeSpectrum.localization_away_comap_range (Localization.Away r) r]
      exact hr
    obtain ⟨w, rfl⟩ := hy
    exact ⟨w, rfl⟩
  · have e := (l ≫ ι).isoOpensRange_hom_ι
    have hcomp : (l ≫ ι).opensRange.ι ≫ h =
        (l ≫ ι).isoOpensRange.inv ≫ Spec.map (CommRingCat.ofHom
          (algebraMap B' (Localization.Away r))) := by
      rw [Iso.eq_inv_comp, ← Category.assoc, e, Category.assoc, hι, ← Spec.map_comp,
        ← CommRingCat.ofHom_comp, ← IsScalarTower.algebraMap_eq]
    rw [hcomp, MorphismProperty.cancel_left_of_respectsIso (@SmoothOfRelativeDimension 1),
      HasRingHomProperty.Spec_iff (P := @SmoothOfRelativeDimension 1)]
    exact RingHom.locally_of RingHom.isStandardSmoothOfRelativeDimension_respectsIso _
      (RingHom.isStandardSmoothOfRelativeDimension_algebraMap (n := 1) |>.mpr H)

section ChartG1

attribute [local instance] ULift.algebra' Polynomial.algebra

variable {A : Type} [CommRing A] {D0 : Scheme.{0}} (i0 : D0 ⟶ P1 A) [IsClosedImmersion i0]
  {U' : Scheme.{0}} (p : U' ⟶ (openCompl i0).toScheme) [IsFinite p] (i j : Fin 2) (hij : i ≠ j)
  (B0 : Type) [CommRing B0] [Algebra A B0] [IsAffine (QB i0 p i j hij B0)]
  (B' : Type) [CommRing B'] [IsDomain B'] [Algebra B0 B'] [Algebra A B'] [IsScalarTower A B0 B']
  [IsNoetherianRing B'] (K' : Type) [Field K'] [Algebra B' K'] [IsFractionRing B' K']

end ChartG1

section Boundary

theorem isEtaleAt_of_formallyEtale_localization {R' K' Q S : Type} [CommRing R'] [IsDomain R']
    [Field K'] [Algebra R' K'] [IsFractionRing R' K'] [CommRing Q] [Algebra R' Q] [CommRing S]
    [Algebra Q S] [Algebra K' S] [Algebra R' S] [IsScalarTower R' Q S] [IsScalarTower R' K' S]
    (M : Submonoid Q) [IsLocalization M S] [Algebra.FormallyEtale K' S] (y : Ideal Q)
    [y.IsPrime] (hy : Disjoint (M : Set Q) y) : Algebra.IsEtaleAt R' y := by
  have hp : (y.map (algebraMap Q S)).IsPrime := IsLocalization.isPrime_of_isPrime_disjoint M S y
    ‹_› hy
  have hc : (y.map (algebraMap Q S)).comap (algebraMap Q S) = y :=
    IsLocalization.comap_map_of_isPrime_disjoint (I := y) M S ‹_› hy
  let T := Localization.AtPrime (y.map (algebraMap Q S))
  have : Algebra.FormallyEtale S T :=
    Algebra.FormallyEtale.of_isLocalization (y.map (algebraMap Q S)).primeCompl
  have : Algebra.FormallyEtale K' T := Algebra.FormallyEtale.comp K' S T
  have : Algebra.FormallyEtale R' K' :=
    Algebra.FormallyEtale.of_isLocalization (nonZeroDivisors R')
  have : IsScalarTower R' K' T := IsScalarTower.of_algebraMap_eq fun x ↦ by
    rw [IsScalarTower.algebraMap_apply R' S T, IsScalarTower.algebraMap_apply R' K' S,
      ← IsScalarTower.algebraMap_apply K' S T]
  have : Algebra.FormallyEtale R' T := Algebra.FormallyEtale.comp R' K' T
  have hT : IsLocalization.AtPrime T y := by
    have := IsLocalization.isLocalization_isLocalization_atPrime_isLocalization M T
      (y.map (algebraMap Q S))
    have hsub : ((y.map (algebraMap Q S)).comap (algebraMap Q S)).primeCompl = y.primeCompl := by
      ext x
      simp only [Ideal.mem_primeCompl_iff, hc]
    change IsLocalization y.primeCompl T
    rw [← hsub]
    exact this
  let e : T ≃ₐ[Q] Localization.AtPrime y := IsLocalization.algEquiv y.primeCompl T _
  exact Algebra.FormallyEtale.of_equiv (e.restrictScalars R')

theorem exists_etale_of_chart {X : Scheme.{0}} {B' Q : Type} [CommRing B'] [CommRing Q]
    [Algebra B' Q] (h : X ⟶ Spec (.of B')) (ι : Spec (.of Q) ⟶ X) [IsOpenImmersion ι]
    (hι : ι ≫ h = Spec.map (CommRingCat.ofHom (algebraMap B' Q))) (y : Spec (.of Q)) (r : Q)
    (hr : r ∉ y.asIdeal) (H : Algebra.Etale B' (Localization.Away r)) :
    ∃ V : X.Opens, ι y ∈ V ∧ Etale (V.ι ≫ h) := by
  let l := Spec.map (CommRingCat.ofHom (algebraMap Q (Localization.Away r)))
  refine ⟨(l ≫ ι).opensRange, ?_, ?_⟩
  · have hy : y ∈ Set.range l := by
      rw [show Set.range l = (PrimeSpectrum.basicOpen r : Set (PrimeSpectrum Q)) from
        PrimeSpectrum.localization_away_comap_range (Localization.Away r) r]
      exact hr
    obtain ⟨w, rfl⟩ := hy
    exact ⟨w, rfl⟩
  · have e := (l ≫ ι).isoOpensRange_hom_ι
    have hcomp : (l ≫ ι).opensRange.ι ≫ h =
        (l ≫ ι).isoOpensRange.inv ≫ Spec.map (CommRingCat.ofHom
          (algebraMap B' (Localization.Away r))) := by
      rw [Iso.eq_inv_comp, ← Category.assoc, e, Category.assoc, hι, ← Spec.map_comp,
        ← CommRingCat.ofHom_comp, ← IsScalarTower.algebraMap_eq]
    rw [hcomp, MorphismProperty.cancel_left_of_respectsIso @Etale,
      HasRingHomProperty.Spec_iff (P := @Etale)]
    exact RingHom.etale_algebraMap.mpr H

end Boundary

section EtaleQuot

attribute [local instance] Polynomial.algebra

variable {R' K' N : Type} [CommRing R'] [IsDomain R'] [IsNoetherianRing R'] [Field K']
  [Algebra R' K'] [IsFractionRing R' K'] [CommRing N] [Algebra R'[X] N] [Algebra R' N]
  [IsScalarTower R' R'[X] N] [Algebra.FiniteType R' N]

variable (K') in

/-- The radical ideal generated by `g` in the generic fibre `K'[X] ⊗ N`. -/
abbrev genBoundary (g : R'[X]) : Ideal (K'[X] ⊗[R'[X]] N) :=
  (Ideal.span {(1 : K'[X]) ⊗ₜ[R'[X]] algebraMap R'[X] N g}).radical

end EtaleQuot

section ChartG2

attribute [local instance] ULift.algebra' Polynomial.algebra

variable {A : Type} [CommRing A] {D0 : Scheme.{0}} (i0 : D0 ⟶ P1 A) [IsClosedImmersion i0]
  {U' : Scheme.{0}} (p : U' ⟶ (openCompl i0).toScheme) [IsFinite p]

/-- The closed complement of the cover `U'B` in its normalization `XB`. -/
def boundaryB (B : Type) [CommRing B] [Algebra A B] [IsNoetherianRing B] :
    TopologicalSpace.Closeds (XB i0 p B) :=
  ⟨(Set.range (toNormB i0 p B))ᶜ, (toNormB i0 p B).isOpenEmbedding.isOpen_range.isClosed_compl⟩

/-- The reduced closed subscheme supported on `boundaryB`. -/
abbrev ZB (B : Type) [CommRing B] [Algebra A B] [IsNoetherianRing B] : Scheme.{0} :=
  (Scheme.IdealSheafData.vanishingIdeal (boundaryB i0 p B)).subscheme

/-- The closed immersion `ZB ⟶ XB`. -/
abbrev iZB (B : Type) [CommRing B] [Algebra A B] [IsNoetherianRing B] : ZB i0 p B ⟶ XB i0 p B :=
  (Scheme.IdealSheafData.vanishingIdeal (boundaryB i0 p B)).subschemeι

theorem range_iZB (B : Type) [CommRing B] [Algebra A B] [IsNoetherianRing B] :
    Set.range (iZB i0 p B) = (Set.range (toNormB i0 p B))ᶜ := by
  rw [iZB, Scheme.IdealSheafData.range_subschemeι]
  simp [boundaryB]

variable (i j : Fin 2) (hij : i ≠ j)
  (B0 : Type) [CommRing B0] [Algebra A B0] [IsAffine (QB i0 p i j hij B0)]
  (B' : Type) [CommRing B'] [IsDomain B'] [Algebra B0 B'] [Algebra A B'] [IsScalarTower A B0 B']
  [IsNoetherianRing B'] (K' : Type) [Field K'] [Algebra B' K'] [IsFractionRing B' K']

end ChartG2

section GenEtale

attribute [local instance] Polynomial.algebra frobB algB0L' frobAlgebra isScalarTower_frob

variable (B0 : Type) [CommRing B0] [IsDomain B0] (e : ℕ) (C0 : Type) [CommRing C0]
  [Algebra B0[X] C0]

theorem formallyEtale_quot_radical_of_equiv {R S A B : Type} [CommRing R] [CommRing S]
    [CommRing A] [CommRing B] [Algebra R S] [Algebra S A] [Algebra S B] [Algebra R A]
    [Algebra R B] [IsScalarTower R S A] [IsScalarTower R S B] (φ : A ≃ₐ[S] B) (x : A) (y : B)
    (hxy : φ x = y) [Algebra.FormallyEtale R (B ⧸ (Ideal.span {y}).radical)] :
    Algebra.FormallyEtale R (A ⧸ (Ideal.span {x}).radical) := by
  have hIJ : (Ideal.span {y}).radical =
      (Ideal.span {x}).radical.map ((φ.restrictScalars R : A ≃ₐ[R] B) : A →+* B) := by
    change _ = Ideal.map ((φ.restrictScalars R).toRingEquiv : A →+* B) _
    rw [Ideal.map_comap_of_equiv, Ideal.comap_radical, ← Ideal.map_comap_of_equiv,
      Ideal.map_span, Set.image_singleton]
    congr 2
    rw [← hxy]
    rfl
  exact Algebra.FormallyEtale.of_equiv
    (Ideal.quotientEquivAlg _ _ (φ.restrictScalars R) hIJ).symm

theorem etale_gen (g0 : B0[X])
    (h : Algebra.Etale (FrobTw (FractionRing B0) e)
      (integralClosure (FrobTw (FractionRing B0) e)[X]
        (BC (FractionRing B0) (CL B0 C0) (FrobTw (FractionRing B0) e)) ⧸
        (Ideal.span {algebraMap (FrobTw (FractionRing B0) e)[X]
          (integralClosure (FrobTw (FractionRing B0) e)[X]
            (BC (FractionRing B0) (CL B0 C0) (FrobTw (FractionRing B0) e)))
          (gE (FractionRing B0) (FrobTw (FractionRing B0) e) (gL B0 g0))}).radical)) :
    Algebra.FormallyEtale (FrobTw (FractionRing B0) e)
      (((FrobTw (FractionRing B0) e)[X] ⊗[(FrobTw B0 e)[X]]
        integralClosure (FrobTw B0 e)[X] (TT B0 e C0)) ⧸
        genBoundary (FrobTw (FractionRing B0) e)
          (N := integralClosure (FrobTw B0 e)[X] (TT B0 e C0))
          (g0.map (algebraMap B0 (FrobTw B0 e)))) := by
  have hpoly : algebraMap (FrobTw B0 e)[X] (FrobTw (FractionRing B0) e)[X]
      (g0.map (algebraMap B0 (FrobTw B0 e))) =
      gE (FractionRing B0) (FrobTw (FractionRing B0) e) (gL B0 g0) := by
    change (g0.map _).map _ = (g0.map _).map _
    rw [Polynomial.map_map, Polynomial.map_map, ← IsScalarTower.algebraMap_eq,
      ← IsScalarTower.algebraMap_eq]
  refine formallyEtale_quot_radical_of_equiv (genIntEquiv B0 e C0)
    ((1 : (FrobTw (FractionRing B0) e)[X]) ⊗ₜ[(FrobTw B0 e)[X]] algebraMap (FrobTw B0 e)[X]
      (integralClosure (FrobTw B0 e)[X] (TT B0 e C0)) (g0.map (algebraMap B0 (FrobTw B0 e))))
    (algebraMap (FrobTw (FractionRing B0) e)[X]
      (integralClosure (FrobTw (FractionRing B0) e)[X]
        (BC (FractionRing B0) (CL B0 C0) (FrobTw (FractionRing B0) e)))
      (gE (FractionRing B0) (FrobTw (FractionRing B0) e) (gL B0 g0))) ?_
  rw [← hpoly, ← (genIntEquiv B0 e C0).commutes]
  congr 1
  rw [Algebra.TensorProduct.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply,
    Algebra.TensorProduct.tmul_one_eq_one_tmul]

end GenEtale

section Final

attribute [local instance] ULift.algebra'

theorem isIntegrallyClosed_away_mul {A : Type} [CommRing A] [IsDomain A] {a : A} (ha : a ≠ 0)
    [IsIntegrallyClosed (Localization.Away a)] {b : A} (hb : b ≠ 0) :
    IsIntegrallyClosed (Localization.Away (b * a)) := by
  have : IsDomain (Localization.Away a) := isDomain_away A ha
  let S := Localization.Away a
  let T := Localization.Away (algebraMap A S b)
  have hb' : algebraMap A S b ≠ 0 := fun h ↦ hb ((injective_algebraMap_away A ha)
    (h.trans (map_zero _).symm))
  have : IsIntegrallyClosed T := isIntegrallyClosed_of_isLocalization (R := S) (S := T)
    (Submonoid.powers (algebraMap A S b)) (powers_le_nonZeroDivisors_of_noZeroDivisors hb')
  have : IsLocalization.Away (b * a) T := IsLocalization.Away.mul S T a b
  exact IsIntegrallyClosed.of_equiv
    (IsLocalization.algEquiv (Submonoid.powers (b * a)) T (Localization.Away (b * a))).toRingEquiv

end Final

section FinalChart

attribute [local instance] ULift.algebra' Polynomial.algebra algPolyMap algC0

variable (K : Type) [Field K] [PerfectField K] {A : Type} [CommRing A] [IsDomain A] [Algebra K A]
  [Algebra.FiniteType K A] {D0 : Scheme.{0}} (i0 : D0 ⟶ P1 A) [IsClosedImmersion i0]
  {U' : Scheme.{0}} (p : U' ⟶ (openCompl i0).toScheme) [IsFinite p] [Etale p] [IsIntegral U']

end FinalChart

end WeilConjectures.TraceFormula.Finiteness


