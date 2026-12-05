-- Prove2me | Definitions.hex_45.hex_d5.Def_WeilConjectures_TraceFormula_FinitenessStratSep
-- name    : WeilConjectures_TraceFormula_FinitenessStratSep
-- status  : Definition
-- author  : @Idealson
-- created : 2026-11-30T14:47:08.676364+00:00
-- url     : https://prove2.me/theorems/45d50a17-19a0-54c2-85a0-b7912ec6be13
-- title:
--   Separable polynomials vanishing on a closed subset of the affine line, after inverting an element
-- statement:
--   Let $A$ be a domain with fraction field $K$, and $f_0\in A[t]$ nonzero.
--   - Over a perfect field, every nonzero $f$ divides some power of a monic separable polynomial $g$ (with $(g,g')=1$).
--   - `awayFrac a`: the injective map $A[1/a]\to K$; finitely many elements of $K$ lie in the image of $A[1/a]$ for suitable $a\ne0$; polynomials and Bézout relations with coefficients in the image lift.
--   - If $K$ is perfect, there are $a\ne0$ and a monic separable $g\in A[1/a][t]$ with $g^N\in(f_0)$ for some $N$.
-- source:
--   Auxiliary material of this formalization (commutative algebra), with no single counterpart in the literature. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Separable polynomials vanishing on a closed subset of the affine line, after inverting an element -/

noncomputable section

open Polynomial

namespace WeilConjectures.TraceFormula.Finiteness

universe u

theorem exists_sep_radical {M : Type*} [Field M] [PerfectField M] {f : M[X]} (hf : f ≠ 0) :
    ∃ g : M[X], g.Monic ∧ IsCoprime g (derivative g) ∧ ∃ n : ℕ, f ∣ g ^ n := by
  classical
  refine ⟨UniqueFactorizationMonoid.radical f, ?_, ?_, ?_⟩
  · unfold UniqueFactorizationMonoid.radical
    apply monic_prod_of_monic
    intro p hp
    rw [UniqueFactorizationMonoid.mem_primeFactors] at hp
    rw [← UniqueFactorizationMonoid.normalize_normalized_factor p hp]
    exact Polynomial.monic_normalize
      (UniqueFactorizationMonoid.ne_zero_of_mem_normalizedFactors hp)
  · exact PerfectField.separable_iff_squarefree.mpr UniqueFactorizationMonoid.squarefree_radical
  · exact UniqueFactorizationMonoid.exists_dvd_radical_self_pow hf

theorem exists_lift_of_coeff {R M : Type*} [CommRing R] [CommRing M] (ψ : R →+* M) {p : M[X]}
    (hc : ∀ k, p.coeff k ∈ Set.range ψ) : ∃ q : R[X], q.map ψ = p :=
  (mem_lifts p).mp ((lifts_iff_coeff_lifts p).mpr hc)

theorem exists_lift_sep {R M : Type*} [CommRing R] [CommRing M] (ψ : R →+* M)
    (hψ : Function.Injective ψ) {fR : R[X]} {g u v h : M[X]} (hg : g.Monic)
    (huv : u * g + v * derivative g = 1) {n : ℕ} (hh : g ^ n = fR.map ψ * h)
    (hcg : ∀ k, g.coeff k ∈ Set.range ψ) (hcu : ∀ k, u.coeff k ∈ Set.range ψ)
    (hcv : ∀ k, v.coeff k ∈ Set.range ψ) (hch : ∀ k, h.coeff k ∈ Set.range ψ) :
    ∃ gR : R[X], gR.Monic ∧ IsCoprime gR (derivative gR) ∧ gR ^ n ∈ Ideal.span {fR} := by
  obtain ⟨gR, rfl⟩ := exists_lift_of_coeff ψ hcg
  obtain ⟨uR, rfl⟩ := exists_lift_of_coeff ψ hcu
  obtain ⟨vR, rfl⟩ := exists_lift_of_coeff ψ hcv
  obtain ⟨hR, rfl⟩ := exists_lift_of_coeff ψ hch
  refine ⟨gR, monic_of_injective hψ hg, ⟨uR, vR, ?_⟩, ?_⟩
  · apply map_injective ψ hψ
    rw [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_mul, ← derivative_map,
      Polynomial.map_one, huv]
  · rw [Ideal.mem_span_singleton]
    refine ⟨hR, map_injective ψ hψ ?_⟩
    rw [Polynomial.map_pow, Polynomial.map_mul, hh]

theorem coeff_mem_range_of_subset {R M : Type*} [CommRing R] [CommRing M] (ψ : R →+* M)
    {p : M[X]} {S : Set M} (hS : (p.coeffs : Set M) ⊆ S) (hSψ : S ⊆ Set.range ψ) (k : ℕ) :
    p.coeff k ∈ Set.range ψ := by
  by_cases hk : p.coeff k = 0
  · exact ⟨0, by rw [hk, map_zero]⟩
  · exact hSψ (hS (coeff_mem_coeffs hk))

section away

variable {A : Type u} [CommRing A] [IsDomain A]

/-- The injective map `A[1/a] → Frac A`, for `a ≠ 0`. -/
def awayFrac (a : A) (ha : a ≠ 0) : Localization.Away a →+* FractionRing A :=
  IsLocalization.Away.lift a (g := algebraMap A (FractionRing A))
    (IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors (mem_nonZeroDivisors_of_ne_zero ha)).isUnit

theorem awayFrac_algebraMap (a : A) (ha : a ≠ 0) (x : A) :
    awayFrac a ha (algebraMap A (Localization.Away a) x) = algebraMap A (FractionRing A) x :=
  IsLocalization.lift_eq _ x

theorem awayFrac_comp (a : A) (ha : a ≠ 0) :
    (awayFrac a ha).comp (algebraMap A (Localization.Away a)) = algebraMap A (FractionRing A) :=
  RingHom.ext (awayFrac_algebraMap a ha)

theorem awayFrac_injective (a : A) (ha : a ≠ 0) : Function.Injective (awayFrac a ha) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  obtain ⟨⟨r, s⟩, hrs⟩ := IsLocalization.surj (Submonoid.powers a) x
  have h1 := congrArg (awayFrac a ha) hrs
  rw [map_mul, hx, zero_mul, awayFrac_algebraMap] at h1
  have hr : r = 0 := IsFractionRing.injective A (FractionRing A) (by rw [← h1, map_zero])
  rw [hr, map_zero] at hrs
  have hs : IsUnit (algebraMap A (Localization.Away a) s) :=
    IsLocalization.map_units (Localization.Away a) s
  exact (hs.mul_left_eq_zero).mp hrs

theorem exists_away_mem_range (S : Finset (FractionRing A)) :
    ∃ (a : A) (ha : a ≠ 0), ∀ s ∈ S, s ∈ Set.range (awayFrac a ha) := by
  classical
  have hsurj : ∀ s : FractionRing A, ∃ (n : A) (d : nonZeroDivisors A),
      IsLocalization.mk' (FractionRing A) n d = s := fun s ↦ by
    obtain ⟨⟨n, d⟩, h⟩ := IsLocalization.mk'_surjective (nonZeroDivisors A) s
    exact ⟨n, d, h⟩
  choose n d hnd using hsurj
  let a := ∏ s ∈ S, (d s : A)
  have ha : a ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun s _ ↦ nonZeroDivisors.ne_zero (d s).2
  refine ⟨a, ha, fun s hs ↦ ?_⟩
  obtain ⟨c, hc⟩ := Finset.dvd_prod_of_mem (fun s ↦ (d s : A)) hs
  refine ⟨IsLocalization.mk' (Localization.Away a) (n s * c) (⟨a, Submonoid.mem_powers a⟩ :
    Submonoid.powers a), ?_⟩
  unfold awayFrac IsLocalization.Away.lift
  rw [IsLocalization.lift_mk'_spec]
  change algebraMap A (FractionRing A) (n s * c) = algebraMap A (FractionRing A) a * s
  have hs' : s * algebraMap A (FractionRing A) (d s) = algebraMap A (FractionRing A) (n s) := by
    have := IsLocalization.mk'_spec (FractionRing A) (n s) (d s)
    rwa [hnd s] at this
  rw [show a = d s * c from hc, map_mul, map_mul, ← hs']
  ring

end away

theorem exists_away_sep_of_perfect {A : Type u} [CommRing A] [IsDomain A]
    [PerfectField (FractionRing A)] {f₀ : A[X]} (hf₀ : f₀ ≠ 0) :
    ∃ (a : A) (_ : a ≠ 0) (g : (Localization.Away a)[X]), g.Monic ∧
      IsCoprime g (derivative g) ∧
      ∃ N : ℕ, g ^ N ∈ Ideal.span {f₀.map (algebraMap A (Localization.Away a))} := by
  classical
  set K := FractionRing A
  have hfK : f₀.map (algebraMap A K) ≠ 0 :=
    (Polynomial.map_ne_zero_iff (IsFractionRing.injective A K)).mpr hf₀
  obtain ⟨g, hg, ⟨u, v, huv⟩, n, h, hh⟩ := exists_sep_radical hfK
  obtain ⟨a, ha, hS⟩ := exists_away_mem_range (g.coeffs ∪ u.coeffs ∪ v.coeffs ∪ h.coeffs)
  have hSψ : ((g.coeffs ∪ u.coeffs ∪ v.coeffs ∪ h.coeffs : Finset K) : Set K) ⊆
      Set.range (awayFrac a ha) := fun s hs ↦ hS s hs
  have hmap : (f₀.map (algebraMap A (Localization.Away a))).map (awayFrac a ha) =
      f₀.map (algebraMap A K) := by
    rw [Polynomial.map_map, awayFrac_comp]
  rw [← hmap] at hh
  obtain ⟨gR, h1, h2, h3⟩ := exists_lift_sep (awayFrac a ha) (awayFrac_injective a ha) hg huv hh
    (coeff_mem_range_of_subset _ (by intro x hx; simp_all) hSψ)
    (coeff_mem_range_of_subset _ (by intro x hx; simp_all) hSψ)
    (coeff_mem_range_of_subset _ (by intro x hx; simp_all) hSψ)
    (coeff_mem_range_of_subset _ (by intro x hx; simp_all) hSψ)
  exact ⟨a, ha, gR, h1, h2, n, h3⟩

end WeilConjectures.TraceFormula.Finiteness


