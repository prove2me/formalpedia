-- Prove2me | Definitions.hex_7c.hex_5d.Def_WeilConjectures_PoincareDuality_TraceFKChartNormRationalOrder
-- name    : WeilConjectures_PoincareDuality_TraceFKChartNormRationalOrder
-- status  : Definition
-- author  : @Idealson
-- created : 2026-11-30T18:04:21.147897+00:00
-- url     : https://prove2.me/theorems/7c5d2a82-08f3-5ab7-8730-a79218ade09e
-- title:
--   Order of a rational function at a height-one prime of a Dedekind domain
-- statement:
--   For a Dedekind domain $A$ with fraction field $K$ and a height-one prime $v$, `finiteExtensionOrder v` is the $v$-adic order $K^\times\to\mathbb Z$; it is additive, inverts with the inverse (`finiteExtensionOrder_inv`), equals the multiplicity on elements of $A$, and lengths of localized quotients by powers are multiplicities times inertia degrees (`length_localization_quotient_pow_eq_mul_inertiaDeg`).
-- source:
--   Stacks Project, Tag 02RT; not checked in the PDF. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib.LinearAlgebra.FreeModule.Norm
import Mathlib.RingTheory.DiscreteValuationRing.Basic
import Mathlib.Data.ENat.BigOperators
import Mathlib.NumberTheory.RamificationInertia.Valuation
import Mathlib.RingTheory.DedekindDomain.Factorization
import Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas
import Mathlib.RingTheory.LocalRing.Length
import Mathlib.RingTheory.Localization.NormTrace
import Mathlib.RingTheory.OrderOfVanishing.Basic
import Mathlib.RingTheory.RamificationInertia.Basic
import Mathlib.RingTheory.Spectrum.Prime.Topology

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Order of a rational function at a height-one prime of a Dedekind domain -/

noncomputable section

open scoped WithZero

namespace WeilConjectures.PoincareDuality.TraceFK

open Ideal IsDedekindDomain IsLocalRing Module

noncomputable def finiteExtensionOrder
    {A K : Type*} [CommRing A] [IsDedekindDomain A] [Field K]
    [Algebra A K] [IsFractionRing A K]
    (v : HeightOneSpectrum A) (x : Kˣ) : ℤ :=
  -WithZero.log (v.valuation K (x : K))

@[simp]
theorem finiteExtensionOrder_inv
    {A K : Type*} [CommRing A] [IsDedekindDomain A] [Field K]
    [Algebra A K] [IsFractionRing A K]
    (v : HeightOneSpectrum A) (x : Kˣ) :
    finiteExtensionOrder v x⁻¹ = -finiteExtensionOrder v x := by
  simp [finiteExtensionOrder]

theorem finiteExtensionOrder_algebraMap_eq_multiplicity
    {A K : Type*} [CommRing A] [IsDedekindDomain A] [Field K]
    [Algebra A K] [IsFractionRing A K]
    (v : HeightOneSpectrum A) (a : A) (ha : a ≠ 0) :
    finiteExtensionOrder v
        (Units.mk0 (algebraMap A K a) (by
          simpa using (FaithfulSMul.algebraMap_injective A K).ne ha)) =
      (multiplicity v.asIdeal (Ideal.span {a}) : ℤ) := by
  have hval : v.valuation K (algebraMap A K a) =
      WithZero.exp (-(multiplicity v.asIdeal (Ideal.span {a}) : ℤ)) := by
    rw [v.valuation_of_algebraMap]
    exact v.intValuation_eq_exp_neg_multiplicity ha
  change -WithZero.log (v.valuation K (algebraMap A K a)) = _
  rw [hval, WithZero.log_exp]
  simp

theorem length_localization_quotient_pow_eq_mul_inertiaDeg
    {A B : Type*} [CommRing A] [IsDedekindDomain A]
    [CommRing B] [IsDedekindDomain B] [Algebra A B]
    [Module.IsTorsionFree A B] [Module.Finite A B]
    (p : HeightOneSpectrum A) (q : HeightOneSpectrum B)
    [q.asIdeal.LiesOver p.asIdeal] (n : ℕ) :
    let Ap := Localization.AtPrime p.asIdeal
    let Bq := Localization.AtPrime q.asIdeal
    letI : Algebra Ap Bq :=
      Localization.AtPrime.algebraOfLiesOver p.asIdeal q.asIdeal
    Module.length Ap (Bq ⧸ maximalIdeal Bq ^ n) =
      n * q.asIdeal.inertiaDeg A := by
  let Ap := Localization.AtPrime p.asIdeal
  let Bq := Localization.AtPrime q.asIdeal
  let : Algebra Ap Bq :=
    Localization.AtPrime.algebraOfLiesOver p.asIdeal q.asIdeal
  dsimp only
  let : IsDiscreteValuationRing Bq :=
    IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain
      B q.ne_bot Bq
  rw [IsLocalRing.length_restrictScalars Ap Bq,
    IsDiscreteValuationRing.length_quotient_pow_maximalIdeal,
    Module.length_eq_finrank p.asIdeal.ResidueField q.asIdeal.ResidueField,
    ← Ideal.inertiaDeg_eq p.asIdeal q.asIdeal]

theorem length_quotient_pow_heightOne_eq_mul_inertiaDeg
    {A B : Type*} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
    [CommRing B] [IsDedekindDomain B] [Algebra A B]
    [Module.IsTorsionFree A B] [Module.Finite A B]
    (q : HeightOneSpectrum B) (n : ℕ) :
    Module.length A (B ⧸ q.asIdeal ^ n) =
      n * q.asIdeal.inertiaDeg A := by
  let p : HeightOneSpectrum A :=
    ⟨maximalIdeal A, (IsLocalRing.maximalIdeal.isMaximal A).isPrime,
      IsDiscreteValuationRing.not_a_field A⟩
  have hqmax : q.asIdeal.IsMaximal := q.isMaximal
  have hunder : q.asIdeal.under A = maximalIdeal A := by
    exact IsLocalRing.eq_maximalIdeal (hqmax.under A)
  let : q.asIdeal.LiesOver p.asIdeal := by
    rw [Ideal.liesOver_iff, hunder]
  let Ap := Localization.AtPrime p.asIdeal
  let Bq := Localization.AtPrime q.asIdeal
  let : Algebra Ap Bq :=
    Localization.AtPrime.algebraOfLiesOver p.asIdeal q.asIdeal
  let eB := IsLocalization.AtPrime.equivQuotMaximalIdealPow q.asIdeal Bq n
  have heB : Module.length A (B ⧸ q.asIdeal ^ n) =
      Module.length A (Bq ⧸ maximalIdeal Bq ^ n) := by
    exact (eB.restrictScalars A).toLinearEquiv.length_eq
  have hUnits : p.asIdeal.primeCompl ≤ IsUnit.submonoid A := by
    intro x hx
    change (x : A) ∉ maximalIdeal A at hx
    change IsUnit (x : A)
    simpa only [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, Classical.not_not] using hx
  let eA := IsLocalization.atUnits A p.asIdeal.primeCompl (S := Ap) hUnits
  rw [heB, Module.length_eq_of_surjective eA.surjective]
  exact length_localization_quotient_pow_eq_mul_inertiaDeg p q n

theorem length_quotient_span_eq_sum_factors_mul_inertiaDeg
    {A B : Type*} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
    [CommRing B] [IsDedekindDomain B] [Algebra A B]
    [Module.IsTorsionFree A B] [Module.Finite A B]
    (x : B) (hx : x ≠ 0) :
    let I : Ideal B := Ideal.span {x}
    let ι := (UniqueFactorizationMonoid.factors I).toFinset
    let q : ι → HeightOneSpectrum B := fun P ↦
      HeightOneSpectrum.ofPrime
        (UniqueFactorizationMonoid.prime_of_factor P.1 (Multiset.mem_toFinset.mp P.2))
    Module.length A (B ⧸ I.restrictScalars A) =
      ∑ P : ι, (Multiset.count P.1 (UniqueFactorizationMonoid.factors I) : ℕ∞) *
        (q P).asIdeal.inertiaDeg A := by
  classical
  let I : Ideal B := Ideal.span {x}
  have hI : I ≠ ⊥ := mt Ideal.span_singleton_eq_bot.mp hx
  let ι := (UniqueFactorizationMonoid.factors I).toFinset
  let q : ι → HeightOneSpectrum B := fun P ↦
    HeightOneSpectrum.ofPrime
      (UniqueFactorizationMonoid.prime_of_factor P.1 (Multiset.mem_toFinset.mp P.2))
  dsimp only
  let eR := IsDedekindDomain.quotientEquivPiFactors hI
  let e : (B ⧸ I) ≃ₐ[A]
      (∀ P : ι, B ⧸ (P.1 : Ideal B) ^
        Multiset.count P.1 (UniqueFactorizationMonoid.factors I)) :=
    { eR with commutes' := fun _ ↦ rfl }
  change Module.length A (B ⧸ I) = _
  rw [e.toLinearEquiv.length_eq, Module.length_pi_of_fintype]
  apply Finset.sum_congr rfl
  intro P _
  exact length_quotient_pow_heightOne_eq_mul_inertiaDeg (q P)
    (Multiset.count P.1 (UniqueFactorizationMonoid.factors I))

private noncomputable def factorsEquivHeightOneDivisors
    {B : Type*} [CommRing B] [IsDedekindDomain B]
    (I : Ideal B) (hI : I ≠ ⊥) :
    (UniqueFactorizationMonoid.factors I).toFinset ≃
      {q : HeightOneSpectrum B // q.asIdeal ∣ I} where
  toFun P :=
    ⟨HeightOneSpectrum.ofPrime
        (UniqueFactorizationMonoid.prime_of_factor P.1 (Multiset.mem_toFinset.mp P.2)),
      UniqueFactorizationMonoid.dvd_of_mem_factors (Multiset.mem_toFinset.mp P.2)⟩
  invFun q := ⟨q.1.asIdeal, Multiset.mem_toFinset.mpr (by
    rw [UniqueFactorizationMonoid.factors_eq_normalizedFactors]
    exact (UniqueFactorizationMonoid.mem_normalizedFactors_iff hI).2
      ⟨q.1.prime, q.2⟩)⟩
  left_inv P := by
    apply Subtype.ext
    rfl
  right_inv q := by
    apply Subtype.ext
    apply HeightOneSpectrum.ext
    rfl

private noncomputable def heightOneEquivPrimesOverDVR
    (A B : Type*) [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
    [CommRing B] [IsDedekindDomain B] [Algebra A B]
    [Module.IsTorsionFree A B] [Module.Finite A B] :
    HeightOneSpectrum B ≃ (maximalIdeal A).primesOver B where
  toFun q := ⟨q.asIdeal, q.isPrime, by
    rw [Ideal.liesOver_iff]
    exact (IsLocalRing.eq_maximalIdeal (q.isMaximal.under A)).symm⟩
  invFun q := ⟨q.1, q.2.1,
    Ideal.ne_bot_of_mem_primesOver (IsDiscreteValuationRing.not_a_field A) q.2⟩
  left_inv q := by ext; rfl
  right_inv q := by ext; rfl

end WeilConjectures.PoincareDuality.TraceFK


