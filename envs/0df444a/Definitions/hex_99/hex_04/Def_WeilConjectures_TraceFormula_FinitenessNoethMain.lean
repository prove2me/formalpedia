-- Prove2me | Definitions.hex_99.hex_04.Def_WeilConjectures_TraceFormula_FinitenessNoethMain
-- name    : WeilConjectures_TraceFormula_FinitenessNoethMain
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T22:00:33.930484+00:00
-- url     : https://prove2.me/theorems/9904bd4e-ee66-5011-ae3b-7bd54f533ad4
-- title:
--   Prime avoidance for minimal primes
-- statement:
--   In a noetherian ring, for a minimal prime $\mathfrak p$ of $J$ there is $c\notin\mathfrak p$ lying in every other minimal prime of $J$ (`exists_not_mem_of_minimalPrimes`); the image of $D(d)\subset\operatorname{Spec}A/\mathfrak p$ in $\operatorname{Spec}A$ (`range_ιAway_gA`).
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_79.hex_b9.Def_WeilConjectures_TraceFormula_FinitenessNoethClosedBC
import Definitions.hex_4a.hex_a6.Def_WeilConjectures_TraceFormula_FinitenessRadGenAssembly

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Prime avoidance for minimal primes -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale

namespace WeilConjectures.TraceFormula.Finiteness

open WeilConjectures.Etale WeilConjectures.ProjLine

set_option backward.isDefEq.respectTransparency.types false

lemma exists_not_mem_of_minimalPrimes {A : Type} [CommRing A] [IsNoetherianRing A]
    {J 𝔭 : Ideal A} (h𝔭 : 𝔭 ∈ J.minimalPrimes) :
    ∃ c : A, c ∉ 𝔭 ∧ ∀ 𝔮 ∈ J.minimalPrimes, 𝔮 ≠ 𝔭 → c ∈ 𝔮 := by
  have hfin := Ideal.finite_minimalPrimes_of_isNoetherianRing A J
  have : 𝔭.IsPrime := h𝔭.1.1
  have hc : ∀ 𝔮 ∈ J.minimalPrimes, 𝔮 ≠ 𝔭 → ∃ c ∈ 𝔮, c ∉ 𝔭 := by
    intro 𝔮 h𝔮 hne
    by_contra hcon
    push_neg at hcon
    exact hne (le_antisymm hcon (h𝔭.2 h𝔮.1 hcon))
  choose! f hf1 hf2 using hc
  let s := hfin.toFinset.filter (· ≠ 𝔭)
  refine ⟨∏ 𝔮 ∈ s, f 𝔮, ?_, fun 𝔮 h𝔮 hne ↦ ?_⟩
  · rw [Ideal.IsPrime.prod_mem_iff]
    rintro ⟨𝔮, h𝔮, hm⟩
    simp only [s, Finset.mem_filter, Set.Finite.mem_toFinset] at h𝔮
    exact hf2 𝔮 h𝔮.1 h𝔮.2 hm
  · have hmem : 𝔮 ∈ s := by simp [s, h𝔮, hne]
    exact Ideal.mem_of_dvd _ (Finset.dvd_prod_of_mem f hmem) (hf1 𝔮 h𝔮 hne)

lemma range_ιAway_gA {A : Type} [CommRing A] (𝔭 : Ideal A) (d : A) :
    Set.range (ιAway (Ideal.Quotient.mk 𝔭 d) ≫ gA A (A ⧸ 𝔭)) =
      {y : Spec (.of A) | 𝔭 ≤ y.asIdeal ∧ d ∉ y.asIdeal} := by
  ext y
  constructor
  · rintro ⟨w, rfl⟩
    have hw' : (ιAway (Ideal.Quotient.mk 𝔭 d)) w ∈
        Set.range (PrimeSpectrum.comap (algebraMap (A ⧸ 𝔭)
          (Localization.Away (Ideal.Quotient.mk 𝔭 d)))) := ⟨w, rfl⟩
    rw [PrimeSpectrum.localization_away_comap_range (Localization.Away (Ideal.Quotient.mk 𝔭 d))
      (Ideal.Quotient.mk 𝔭 d)] at hw'
    refine ⟨fun a ha ↦ ?_, fun hd ↦ hw' ?_⟩
    · change Ideal.Quotient.mk 𝔭 a ∈ ((ιAway (Ideal.Quotient.mk 𝔭 d)) w).asIdeal
      rw [Ideal.Quotient.eq_zero_iff_mem.mpr ha]
      exact zero_mem _
    · exact hd
  · rintro ⟨h1, h2⟩
    have hy : y ∈ Set.range (PrimeSpectrum.comap (Ideal.Quotient.mk 𝔭)) := by
      rw [range_comap_of_surjective _ _ Ideal.Quotient.mk_surjective, Ideal.mk_ker]
      exact h1
    obtain ⟨y', rfl⟩ := hy
    have hy' : y' ∈ Set.range (PrimeSpectrum.comap (algebraMap (A ⧸ 𝔭)
        (Localization.Away (Ideal.Quotient.mk 𝔭 d)))) := by
      rw [PrimeSpectrum.localization_away_comap_range (Localization.Away (Ideal.Quotient.mk 𝔭 d))
      (Ideal.Quotient.mk 𝔭 d)]
      exact h2
    obtain ⟨w, rfl⟩ := hy'
    exact ⟨w, rfl⟩

variable (K : Type) [Field K] [PerfectField K] {A : Type} [CommRing A] [Algebra K A]
  [Algebra.FiniteType K A] {F : SmallEtaleAbelianSheaf (P1 A)} (hF : IsConstructibleTorsion F)
  (n : ℕ) (hn : IsUnit (n : A)) (hnF : n • 𝟙 F = 0)

end WeilConjectures.TraceFormula.Finiteness


