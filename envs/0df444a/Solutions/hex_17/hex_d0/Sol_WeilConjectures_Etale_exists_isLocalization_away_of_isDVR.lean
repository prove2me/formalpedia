-- Prove2me | solution 1 for WeilConjectures.Etale.exists_isLocalization_away_of_isDVR
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-01T22:21:14.52463+00:00
-- url     : https://prove2.me/submissions/3e0bb0a0-dd95-4baf-b3bb-63f822b787d1

import Mathlib

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.exists_isLocalization_away_of_isDVR`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false
set_option linter.style.haveILetI false

noncomputable section

open scoped nonZeroDivisors

namespace WeilConjectures.Etale

/-- Inverting the uniformizer of $A_{\mathfrak p}$ inverts all nonzero elements of $A$ -/
theorem _root_.solution (A : Type) [CommRing A] [IsDomain A] (p : Ideal A)
    [p.IsPrime] [IsDiscreteValuationRing (Localization.AtPrime p)] (π : A)
    (hπ : Irreducible (algebraMap A (Localization.AtPrime p) π))
    (H : Type) [CommRing H] [IsDomain H] [Algebra A H] [FaithfulSMul A H]
    (R BF : Type) [CommRing R] [Algebra H R] [IsLocalization (p.primeCompl.map (algebraMap A H)) R]
    [CommRing BF] [Algebra H BF] [IsLocalization (Algebra.algebraMapSubmonoid H A⁰) BF] :
    ∃ (_ : Algebra R BF) (_ : IsScalarTower H R BF),
      IsLocalization.Away (algebraMap H R (algebraMap A H π)) BF := by
  classical
  set Ap := Localization.AtPrime p
  have hinjA : Function.Injective (algebraMap A H) := FaithfulSMul.algebraMap_injective A H
  have hA0 : ∀ a : A, a ≠ 0 → a ∈ A⁰ := fun a ha ↦ mem_nonZeroDivisors_of_ne_zero ha
  have hunit : ∀ a : A, a ≠ 0 → IsUnit (algebraMap H BF (algebraMap A H a)) := fun a ha ↦
    IsLocalization.map_units BF (⟨algebraMap A H a, a, hA0 a ha, rfl⟩ :
      Algebra.algebraMapSubmonoid H A⁰)
  have hinjH : Function.Injective (algebraMap H BF) := by
    refine IsLocalization.injective BF (M := Algebra.algebraMapSubmonoid H A⁰) ?_
    rintro _ ⟨a, ha, rfl⟩
    exact mem_nonZeroDivisors_of_ne_zero fun h ↦ nonZeroDivisors.ne_zero ha
      (hinjA (h.trans (map_zero _).symm))
  have hp0 : ∀ s ∈ p.primeCompl, s ≠ 0 := fun s hs h ↦ hs (h ▸ p.zero_mem)
  have hunitR : ∀ y : p.primeCompl.map (algebraMap A H), IsUnit (algebraMap H BF y) := by
    rintro ⟨_, s, hs, rfl⟩
    exact hunit s (hp0 s hs)
  letI : Algebra R BF := (IsLocalization.lift hunitR).toAlgebra
  haveI : IsScalarTower H R BF := IsScalarTower.of_algebraMap_eq' (IsLocalization.lift_comp hunitR).symm
  refine ⟨inferInstance, inferInstance, ?_⟩
  have hπ0 : π ≠ 0 := fun h ↦ hπ.ne_zero (by rw [h, map_zero])
  have hx : algebraMap R BF (algebraMap H R (algebraMap A H π)) = algebraMap H BF (algebraMap A H π) :=
    (IsScalarTower.algebraMap_apply H R BF _).symm
  refine (isLocalization_iff _ _).mpr ⟨?_, ?_, ?_⟩
  · rintro ⟨_, k, rfl⟩
    rw [map_pow, hx]
    exact (hunit π hπ0).pow k
  · intro z
    obtain ⟨⟨h, ⟨_, a, ha, rfl⟩⟩, hz⟩ := IsLocalization.surj (Algebra.algebraMapSubmonoid H A⁰) z
    have ha0 : a ≠ 0 := nonZeroDivisors.ne_zero ha
    have hapne : algebraMap A Ap a ≠ 0 := fun h ↦ ha0 (IsLocalization.injective Ap
      p.primeCompl_le_nonZeroDivisors (h.trans (map_zero _).symm))
    obtain ⟨k, u, hu⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hapne hπ
    obtain ⟨⟨t, s⟩, hts⟩ := IsLocalization.mk'_surjective p.primeCompl (u : Ap)
    have hts' : IsLocalization.mk' Ap t s = (u : Ap) := hts
    have ht : t ∈ p.primeCompl := by
      rw [← IsLocalization.AtPrime.isUnit_mk'_iff Ap p t s, hts']
      exact u.isUnit

    have hsa : (s : A) * a = t * π ^ k := by
      apply IsLocalization.injective Ap p.primeCompl_le_nonZeroDivisors
      rw [map_mul, map_mul, map_pow, hu, ← hts', ← mul_assoc, IsLocalization.mk'_spec']
    let tt : p.primeCompl.map (algebraMap A H) := ⟨algebraMap A H t, t, ht, rfl⟩
    refine ⟨⟨IsLocalization.mk' R (algebraMap A H s * h) tt,
      ⟨_, k, rfl⟩⟩, ?_⟩
    change z * algebraMap R BF (algebraMap H R (algebraMap A H π) ^ k) =
      algebraMap R BF (IsLocalization.mk' R (algebraMap A H s * h) tt)
    have hut : IsUnit (algebraMap H BF (algebraMap A H t)) := hunit t (hp0 t ht)
    apply hut.mul_left_cancel
    have h1 : algebraMap H BF (algebraMap A H t) *
        algebraMap R BF (IsLocalization.mk' R (algebraMap A H s * h) tt) =
        algebraMap H BF (algebraMap A H s * h) := by
      rw [IsScalarTower.algebraMap_apply H R BF (algebraMap A H t), ← map_mul]
      rw [show algebraMap H R (algebraMap A H t) * IsLocalization.mk' R (algebraMap A H s * h) tt =
        algebraMap H R (algebraMap A H s * h) from IsLocalization.mk'_spec' R _ tt]
      exact (IsScalarTower.algebraMap_apply H R BF _).symm
    rw [h1, map_pow, hx, map_mul]
    have hz' : z * algebraMap H BF (algebraMap A H a) = algebraMap H BF h := hz
    rw [← hz']
    have h2 : algebraMap H BF (algebraMap A H (t * π ^ k)) =
        algebraMap H BF (algebraMap A H (s * a)) := by rw [hsa]
    simp only [map_mul, map_pow] at h2
    linear_combination z * h2
  · intro r₁ r₂ hr
    refine ⟨1, ?_⟩
    simp only [OneMemClass.coe_one, one_mul]
    have hinjR : Function.Injective (algebraMap R BF) := by
      rw [injective_iff_map_eq_zero]
      intro r hr0
      obtain ⟨⟨h, y⟩, hy⟩ := IsLocalization.surj (p.primeCompl.map (algebraMap A H)) r
      have : algebraMap H BF h = 0 := by
        rw [IsScalarTower.algebraMap_apply H R BF, ← hy, map_mul, hr0, zero_mul]
      have hh : h = 0 := hinjH (this.trans (map_zero _).symm)
      rw [hh, map_zero] at hy
      exact (IsLocalization.map_units R y).mul_left_eq_zero.mp hy
    exact hinjR hr

end WeilConjectures.Etale
end

end
