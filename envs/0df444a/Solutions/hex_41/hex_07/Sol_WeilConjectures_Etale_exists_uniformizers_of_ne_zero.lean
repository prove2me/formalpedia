-- Prove2me | solution 1 for WeilConjectures.Etale.exists_uniformizers_of_ne_zero
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-01T22:49:04.925608+00:00
-- url     : https://prove2.me/submissions/0b8343d2-82ab-4dec-8d70-e44c43bdddfd

import Mathlib
import Theorems.hex_d0.hex_ee.Thm_WeilConjectures_Etale_eq_of_le_of_height_eq_one
import Theorems.hex_ed.hex_22.Thm_WeilConjectures_Etale_exists_generator_maximalIdeal_of_height_eq_one

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.exists_uniformizers_of_ne_zero`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false
set_option linter.style.haveILetI false

noncomputable section

open IsLocalRing

namespace WeilConjectures.Etale

/-- Height one primes containing a nonzero element and their uniformizers -/
theorem _root_.solution (A : Type) [CommRing A] [IsDomain A] [IsNoetherianRing A]
    [IsIntegrallyClosed A] (f : A) (hf : f ≠ 0) :
    ∃ s : Finset (Ideal A), (∀ p ∈ s, p.IsPrime ∧ p.height = 1 ∧ f ∈ p) ∧
      (∀ p : Ideal A, p.IsPrime → p.height = 1 → f ∈ p → p ∈ s) ∧
      ∀ p ∈ s, ∃ π : A, π ∈ p ∧ π ≠ 0 ∧ (∀ a ∈ p, ∃ t, t ∉ p ∧ t * a ∈ Ideal.span {π}) ∧
        ∀ q ∈ s, q ≠ p → π ∉ q := by
  classical
  have hfin := Ideal.finite_minimalPrimes_of_isNoetherianRing A (Ideal.span {f})
  let s : Finset (Ideal A) := hfin.toFinset.filter (fun p ↦ p.height = 1)
  have hmem : ∀ p, p ∈ s ↔ p ∈ (Ideal.span {f}).minimalPrimes ∧ p.height = 1 := by
    intro p
    simp [s]
  have hs1 : ∀ p ∈ s, p.IsPrime ∧ p.height = 1 ∧ f ∈ p := by
    intro p hp
    obtain ⟨hmin, hh⟩ := (hmem p).mp hp
    exact ⟨hmin.1.1, hh, hmin.1.2 (Ideal.mem_span_singleton_self f)⟩
  have hs2 : ∀ p : Ideal A, p.IsPrime → p.height = 1 → f ∈ p → p ∈ s := by
    intro p hp hh hfp
    refine (hmem p).mpr ⟨⟨⟨hp, (Ideal.span_singleton_le_iff_mem p).mpr hfp⟩, ?_⟩, hh⟩
    intro q ⟨hq, hfq⟩ hqp
    haveI := hq
    have hq0 : q ≠ ⊥ := fun h ↦ hf (by
      have := hfq (Ideal.mem_span_singleton_self f)
      rwa [h, Ideal.mem_bot] at this)
    exact (eq_of_le_of_height_eq_one hq0 hqp hh).ge
  refine ⟨s, hs1, hs2, fun p hp ↦ ?_⟩
  obtain ⟨hpP, hph, hfp⟩ := hs1 p hp
  haveI := hpP
  let Ap := Localization.AtPrime p
  have hM : p.primeCompl ≤ nonZeroDivisors A := Ideal.primeCompl_le_nonZeroDivisors p
  haveI : IsDomain Ap := IsLocalization.isDomain_of_le_nonZeroDivisors _ hM
  obtain ⟨ϖ, hϖ⟩ := exists_generator_maximalIdeal_of_height_eq_one p hph
  have hinj : Function.Injective (algebraMap A Ap) := IsLocalization.injective Ap hM

  have hfm : algebraMap A Ap f ∈ maximalIdeal Ap :=
    (IsLocalization.AtPrime.to_map_mem_maximal_iff Ap p f).mpr hfp
  have hϖ0 : ϖ ≠ 0 := by
    intro h
    rw [hϖ, h, Ideal.span_singleton_eq_bot.mpr rfl, Ideal.mem_bot] at hfm
    exact hf (hinj (hfm.trans (map_zero _).symm))
  have hϖm : ϖ ∈ maximalIdeal Ap := by rw [hϖ]; exact Ideal.mem_span_singleton_self ϖ

  let J : Ideal A := (maximalIdeal Ap ^ 2).comap (algebraMap A Ap)
  have hpJ : ¬ p ≤ J := by
    intro hle
    obtain ⟨⟨a, t⟩, hat⟩ := IsLocalization.mk'_surjective p.primeCompl ϖ
    have ha : a ∈ p := by
      by_contra ha
      apply (IsLocalRing.mem_maximalIdeal _).mp hϖm
      rw [← hat]
      exact (IsLocalization.AtPrime.isUnit_mk'_iff Ap p a t).mpr ha
    have haJ := hle ha
    simp only [J, Ideal.mem_comap] at haJ
    have heq : algebraMap A Ap a = ϖ * algebraMap A Ap t := by
      rw [← hat, IsLocalization.mk'_spec]
    rw [heq, hϖ, Ideal.span_singleton_pow, Ideal.mem_span_singleton] at haJ
    obtain ⟨c, hc⟩ := haJ
    have hu : IsUnit (algebraMap A Ap t) := IsLocalization.map_units Ap t
    obtain ⟨u, hu'⟩ := hu
    have h1 : ϖ * (1 - ϖ * (c * ↑u⁻¹)) = 0 := by
      have : ϖ * algebraMap A Ap t = ϖ ^ 2 * c := hc
      rw [← hu'] at this
      have h2 : ϖ = ϖ ^ 2 * c * ↑u⁻¹ := by
        calc ϖ = ϖ * ↑u * ↑u⁻¹ := by rw [mul_assoc, Units.mul_inv, mul_one]
          _ = ϖ ^ 2 * c * ↑u⁻¹ := by rw [this]
      linear_combination h2
    rcases mul_eq_zero.mp h1 with h | h
    · exact hϖ0 h
    · have hunit : IsUnit ϖ := isUnit_iff_exists_inv.mpr ⟨c * ↑u⁻¹, by linear_combination -h⟩
      exact (IsLocalRing.mem_maximalIdeal _).mp hϖm hunit

  let g : Option (Ideal A) → Ideal A := fun i ↦ i.elim J id
  let T : Finset (Option (Ideal A)) := insert none ((s.erase p).image some)
  have hprime : ∀ i ∈ T, i ≠ none → i ≠ none → (g i).IsPrime := by
    intro i hi hne _
    simp only [T, Finset.mem_insert, Finset.mem_image, Finset.mem_erase] at hi
    rcases hi with rfl | ⟨q, ⟨_, hq⟩, rfl⟩
    · exact absurd rfl hne
    · exact (hs1 q hq).1
  have hnot : ¬ ((p : Set A) ⊆ ⋃ i ∈ (↑T : Set (Option (Ideal A))), g i) := by
    rw [Ideal.subset_union_prime none none hprime]
    rintro ⟨i, hi, hle⟩
    simp only [T, Finset.mem_insert, Finset.mem_image, Finset.mem_erase] at hi
    rcases hi with rfl | ⟨q, ⟨hqp, hq⟩, rfl⟩
    · exact hpJ hle
    · have hqmin := ((hmem q).mp hq).1
      haveI := (hs1 q hq).1
      exact hqp (le_antisymm (hqmin.2 ⟨hpP, (Ideal.span_singleton_le_iff_mem p).mpr hfp⟩ hle) hle)
  obtain ⟨π, hπp, hπT⟩ := Set.not_subset.mp hnot
  simp only [Set.mem_iUnion, not_exists] at hπT
  have hπJ : π ∉ J := fun h ↦ hπT none (by simp [T]) h
  have hπq : ∀ q ∈ s, q ≠ p → π ∉ q := fun q hq hqp h ↦
    hπT (some q) (by simp [T, hq, hqp]) h
  have hπ0 : π ≠ 0 := by
    rintro rfl
    exact hπJ (Ideal.zero_mem _)

  have hπm : algebraMap A Ap π ∈ maximalIdeal Ap :=
    (IsLocalization.AtPrime.to_map_mem_maximal_iff Ap p π).mpr hπp
  rw [hϖ, Ideal.mem_span_singleton] at hπm
  obtain ⟨y, hy⟩ := hπm
  have hyu : IsUnit y := by
    by_contra hyn
    have hym : y ∈ maximalIdeal Ap := (IsLocalRing.mem_maximalIdeal _).mpr hyn
    rw [hϖ, Ideal.mem_span_singleton] at hym
    obtain ⟨z, hz⟩ := hym
    apply hπJ
    simp only [J, Ideal.mem_comap]
    rw [hy, hz, hϖ, Ideal.span_singleton_pow, Ideal.mem_span_singleton]
    exact ⟨z, by ring⟩
  have hspan : maximalIdeal Ap = Ideal.span {algebraMap A Ap π} := by
    rw [hϖ, hy]
    exact (Ideal.span_singleton_mul_right_unit hyu ϖ).symm
  refine ⟨π, hπp, hπ0, fun a ha ↦ ?_, hπq⟩
  have ham : algebraMap A Ap a ∈ maximalIdeal Ap :=
    (IsLocalization.AtPrime.to_map_mem_maximal_iff Ap p a).mpr ha
  rw [hspan, Ideal.mem_span_singleton] at ham
  obtain ⟨z, hz⟩ := ham
  obtain ⟨⟨b, t⟩, hbt⟩ := IsLocalization.mk'_surjective p.primeCompl z
  have heq : algebraMap A Ap (t * a) = algebraMap A Ap (π * b) := by
    rw [map_mul, hz, ← hbt, map_mul]
    rw [mul_left_comm, IsLocalization.mk'_spec']
  obtain ⟨c, hc⟩ := (IsLocalization.eq_iff_exists p.primeCompl Ap).mp heq
  refine ⟨c * t, fun h ↦ ?_, ?_⟩
  · rcases hpP.mem_or_mem h with h | h
    · exact c.2 h
    · exact t.2 h
  · rw [Ideal.mem_span_singleton]
    exact ⟨c * b, by linear_combination hc⟩

end WeilConjectures.Etale
end

end
