-- Prove2me | Definitions.hex_3a.hex_b1.Def_WeilConjectures_Curve_Valuations
-- name    : WeilConjectures_Curve_Valuations
-- status  : Definition
-- author  : @Idealson
-- created : 2026-11-30T14:39:37.662076+00:00
-- url     : https://prove2.me/theorems/3ab13900-9bbc-58f7-9b20-988ca69ca88e
-- title:
--   Valuations of a Dedekind domain at a prime and under étale extensions
-- statement:
--   - For a height-one prime $q$ of a Dedekind domain $R$, $R_q$ is a discrete valuation ring (instance `isDiscreteValuationRing_localization`) and the $q$-adic valuation of $R$ agrees with that of $R_q$ (`maxHOS`: the maximal ideal of a DVR as a height-one prime); uniformizers have valuation $e^{-1}$, units valuation $1$.
--   - A local map of DVRs sending a uniformizer to a uniformizer preserves valuations; for an étale extension $B'\to B$ of Dedekind domains and a height-one prime $q$ of $B$ over a nonzero prime (`underHOS`), $v_q$ restricts to $v_{q\cap B'}$ on $B'$ and on fraction fields; valuations are invariant under ring isomorphisms.
-- source:
--   Auxiliary material of this formalization (commutative algebra), with no single counterpart in the literature. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_ad.hex_b2.Def_WeilConjectures_Curve_DVRUnramified
import Definitions.hex_1a.hex_70.Def_WeilConjectures_Curve_EtaleAlgebra

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Valuations of a Dedekind domain at a prime and under étale extensions -/

open IsLocalRing IsDedekindDomain WithZero

namespace WeilConjectures.Curve

lemma eq_of_forall_le_exp_iff {a b : ℤᵐ⁰} (ha : a ≤ 1) (hb : b ≤ 1)
    (h : ∀ n : ℕ, a ≤ exp (-(n : ℤ)) ↔ b ≤ exp (-(n : ℤ))) : a = b := by
  have key : ∀ {a b : ℤᵐ⁰}, a ≤ 1 → (∀ n : ℕ, a ≤ exp (-(n : ℤ)) → b ≤ exp (-(n : ℤ))) →
      b ≤ a := by
    intro a b ha hab
    by_cases ha0 : a = 0
    · subst ha0
      by_contra hb
      push Not at hb
      have hb0 : b ≠ 0 := ne_of_gt hb
      obtain ⟨m, rfl⟩ : ∃ m, b = exp m := ⟨log b, (exp_log hb0).symm⟩
      have := hab ((-m + 1).toNat) (by exact zero_le)
      rw [exp_le_exp] at this
      omega
    · obtain ⟨l, rfl⟩ : ∃ l, a = exp l := ⟨log a, (exp_log ha0).symm⟩
      have hla : l ≤ 0 := by
        rw [← exp_zero, exp_le_exp] at ha
        exact ha
      have := hab ((-l).toNat) (by
        rw [exp_le_exp]
        omega)
      refine this.trans ?_
      rw [exp_le_exp]
      omega
  exact le_antisymm (key hb fun n ↦ (h n).2) (key ha fun n ↦ (h n).1)

/-- The maximal ideal of a discrete valuation ring, as a height-one prime. -/
def maxHOS (R : Type*) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] :
    HeightOneSpectrum R :=
  ⟨maximalIdeal R, inferInstance, IsDiscreteValuationRing.not_a_field R⟩

section Localization

variable {R : Type*} [CommRing R] [IsDedekindDomain R] (q : HeightOneSpectrum R)

/-- The localization of a Dedekind domain at a height-one prime is a discrete valuation ring. -/
instance isDiscreteValuationRing_localization : IsDiscreteValuationRing (Localization.AtPrime q.asIdeal) :=
  IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain R q.ne_bot _

lemma mem_pow_iff_localization (r : R) (n : ℕ) :
    r ∈ q.asIdeal ^ n ↔
      algebraMap R (Localization.AtPrime q.asIdeal) r ∈ maximalIdeal _ ^ n := by
  rw [← Localization.AtPrime.map_eq_maximalIdeal, ← Ideal.map_pow]
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn
    simp [Ideal.map_top]
  constructor
  · exact fun h ↦ Ideal.mem_map_of_mem _ h
  · intro h
    have hprim : (q.asIdeal ^ n).IsPrimary := by
      apply Ideal.isPrimary_of_isMaximal_radical
      rw [Ideal.radical_pow _ hn.ne', q.isPrime.radical]
      exact q.isMaximal
    have hdisj : Disjoint (q.asIdeal.primeCompl : Set R) ((q.asIdeal ^ n : Ideal R) : Set R) := by
      rw [Set.disjoint_left]
      intro x hx hxn
      exact hx (Ideal.pow_le_self hn.ne' hxn)
    rw [← IsLocalization.under_map_of_isPrimary_disjoint q.asIdeal.primeCompl
      (Localization.AtPrime q.asIdeal) hprim hdisj]
    exact h

theorem intValuation_localization (r : R) :
    (maxHOS (Localization.AtPrime q.asIdeal)).intValuation
        (algebraMap R (Localization.AtPrime q.asIdeal) r) = q.intValuation r :=
  eq_of_forall_le_exp_iff (HeightOneSpectrum.intValuation_le_one _ _)
    (HeightOneSpectrum.intValuation_le_one _ _) fun n ↦ by
      rw [HeightOneSpectrum.intValuation_le_pow_iff_mem,
        HeightOneSpectrum.intValuation_le_pow_iff_mem]
      exact (mem_pow_iff_localization q r n).symm

end Localization

section DVRMap

variable {R R' : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [CommRing R']
  [IsDomain R'] [IsDiscreteValuationRing R']

lemma intValuation_irreducible {ϖ : R} (hϖ : Irreducible ϖ) :
    (maxHOS R).intValuation ϖ = exp (-1 : ℤ) :=
  HeightOneSpectrum.intValuation_singleton _ hϖ.ne_zero
    ((IsDiscreteValuationRing.irreducible_iff_uniformizer ϖ).1 hϖ)

lemma intValuation_unit (u : Rˣ) : (maxHOS R).intValuation (u : R) = 1 :=
  HeightOneSpectrum.intValuation_eq_one_iff.2 fun h ↦ (mem_maximalIdeal _).1 h u.isUnit

theorem intValuation_map_of_irreducible (β : R' →+* R) [IsLocalHom β] {ϖ : R'}
    (hϖ : Irreducible ϖ) (hβ : Irreducible (β ϖ)) (x : R') :
    (maxHOS R).intValuation (β x) = (maxHOS R').intValuation x := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  obtain ⟨n, u, rfl⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hx hϖ
  have hu : IsUnit (β u) := u.isUnit.map β
  rw [map_mul, map_pow, Valuation.map_mul, Valuation.map_mul, Valuation.map_pow,
    Valuation.map_pow, intValuation_irreducible hβ, intValuation_irreducible hϖ,
    intValuation_unit u, ← hu.unit_spec, intValuation_unit]

end DVRMap

section Etale

variable {B' B : Type*} [CommRing B'] [CommRing B] [IsDedekindDomain B'] [IsDedekindDomain B]
  [Algebra B' B] [Algebra.Etale B' B] (q : HeightOneSpectrum B) (hq : q.asIdeal.under B' ≠ ⊥)

/-- The contraction to `B'` of a height-one prime of `B` lying over a nonzero prime. -/
def underHOS : HeightOneSpectrum B' := ⟨q.asIdeal.under B', Ideal.IsPrime.under B' q.asIdeal, hq⟩

theorem intValuation_etale (r : B') :
    q.intValuation (algebraMap B' B r) = (underHOS q hq).intValuation r := by
  let q' := underHOS q hq
  have : q.asIdeal.LiesOver q'.asIdeal := ⟨rfl⟩
  let := Localization.AtPrime.algebraOfLiesOver q'.asIdeal q.asIdeal
  rw [← intValuation_localization q, ← intValuation_localization q']
  have htow : algebraMap B (Localization.AtPrime q.asIdeal) (algebraMap B' B r) =
      algebraMap (Localization.AtPrime q'.asIdeal) (Localization.AtPrime q.asIdeal)
        (algebraMap B' (Localization.AtPrime q'.asIdeal) r) := by
    rw [← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply]
  rw [htow]
  have : IsLocalHom (algebraMap (Localization.AtPrime q'.asIdeal)
      (Localization.AtPrime q.asIdeal)) := by
    rw [Localization.AtPrime.IsLiesOverAlgebra.algebraMap_eq]
    infer_instance
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible (Localization.AtPrime q'.asIdeal)
  exact intValuation_map_of_irreducible _ hϖ
    (irreducible_algebraMap (map_maximalIdeal_localization q'.asIdeal q.asIdeal) hϖ) _

theorem valuation_etale (L' L : Type*) [Field L'] [Field L] [Algebra B' L'] [IsFractionRing B' L']
    [Algebra B L] [IsFractionRing B L] (σ : L' →+* L)
    (hσ : ∀ b, σ (algebraMap B' L' b) = algebraMap B L (algebraMap B' B b)) (x : L') :
    q.valuation L (σ x) = (underHOS q hq).valuation L' x := by
  obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := B') x
  rw [map_div₀, hσ, hσ, map_div₀, map_div₀, HeightOneSpectrum.valuation_of_algebraMap,
    HeightOneSpectrum.valuation_of_algebraMap, HeightOneSpectrum.valuation_of_algebraMap,
    HeightOneSpectrum.valuation_of_algebraMap, intValuation_etale, intValuation_etale]

end Etale

section UnderBot

variable {B' B : Type*} [CommRing B'] [CommRing B] [IsDedekindDomain B'] [IsDomain B]
  [Algebra B' B] [Algebra.Etale B' B]

lemma under_ne_bot {q : Ideal B} [q.IsPrime] (hq : q ≠ ⊥) : q.under B' ≠ ⊥ := by
  intro h
  have hF := isField_localization_of_under_eq_bot (A := B') q h
  have hm : maximalIdeal (Localization.AtPrime q) = ⊥ := (isField_iff_maximalIdeal_eq).1 hF
  have h1 := Localization.AtPrime.under_maximalIdeal (I := q)
  rw [hm] at h1
  apply hq
  rw [← h1]
  exact Ideal.comap_bot_of_injective _
    (IsLocalization.injective (Localization.AtPrime q) q.primeCompl_le_nonZeroDivisors)

end UnderBot

section Transport

theorem valuation_map_of_comp {R K L : Type*} [CommRing R] [IsDedekindDomain R] [Field K] [Field L]
    [Algebra R K] [IsFractionRing R K] [Algebra R L] [IsFractionRing R L] (v : HeightOneSpectrum R)
    (σ : K →+* L) (hσ : ∀ r, σ (algebraMap R K r) = algebraMap R L r) (x : K) :
    v.valuation L (σ x) = v.valuation K x := by
  obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := R) x
  rw [map_div₀, hσ, hσ, map_div₀, map_div₀, HeightOneSpectrum.valuation_of_algebraMap,
    HeightOneSpectrum.valuation_of_algebraMap, HeightOneSpectrum.valuation_of_algebraMap,
    HeightOneSpectrum.valuation_of_algebraMap]

theorem intValuation_ringEquiv {R R' : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [CommRing R'] [IsDomain R'] [IsDiscreteValuationRing R'] (e : R ≃+* R') (r : R) :
    (maxHOS R').intValuation (e r) = (maxHOS R).intValuation r := by
  have : IsLocalHom (e : R →+* R') := inferInstance
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible R
  exact intValuation_map_of_irreducible (e : R →+* R') hϖ (hϖ.map e) r

end Transport

end WeilConjectures.Curve


