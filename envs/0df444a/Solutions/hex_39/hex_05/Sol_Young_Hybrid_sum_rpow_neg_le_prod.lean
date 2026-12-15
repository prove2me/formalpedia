-- Prove2me | solution 1 for Young.Hybrid.sum_rpow_neg_le_prod
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T18:41:58.988324+00:00
-- url     : https://prove2.me/submissions/00616c61-c908-4848-8218-6c59b6f9ec25

/-
Copyright 2026 Rasmus Rahbek Østergaard and contributors. Licensed under the Apache License 2.0.
-/
import Definitions.hex_c9.hex_de.Def_Young_Hybrid_SmoothCount
import Mathlib

/-!
# Counting smooth numbers: `#{n ≤ X : n ∣ m^∞} ≪_ε (Xm)^ε`

`card_smooth_le_rpow`: for every `ε > 0` there is `C` with
`#{1 ≤ n ≤ X : every prime factor of n divides m} ≤ C X^ε m^ε`.

This is Rankin's trick: the count is at most `∑ (X/n)^ε ≤ X^ε ∏_{p ∣ m} (1 - p^{-ε})⁻¹`
(Mathlib's Euler product over `factoredNumbers`), and a local factor is at most `p^ε` when
`p^ε ≥ 2` and at most `(1 - 2^{-ε})⁻¹ p^ε` otherwise; there are at most `2^{1/ε} + 1` primes of
the second kind.

In the blueprint this bounds the multiplicity of the gcd parametrization (the paper's (5.18)
holds with a factor `N^ε`) and the number of `r₀ ∣ (kg₁g₂)^∞` and `r_g ∣ (g₁g₂)^∞`.
-/

open Finset Real

namespace Young.Hybrid



theorem rpowNegHom_apply (ε : ℝ) (n : ℕ) : rpowNegHom ε n = (n : ℝ) ^ (-ε) := rfl









end Young.Hybrid



open Finset Real
open Young
open Young.Hybrid

/-- Rankin's trick: `∑_{n ∈ S} n^{-ε} ≤ ∏_{p ∣ m} (1 - p^{-ε})⁻¹` for any finite set `S` of
positive integers whose prime factors divide `m`. -/
theorem solution {ε : ℝ} (hε : 0 < ε) (m : ℕ) (S : Finset ℕ)
    (hS : ∀ n ∈ S, n ≠ 0 ∧ n.primeFactors ⊆ m.primeFactors) :
    ∑ n ∈ S, (n : ℝ) ^ (-ε) ≤ ∏ p ∈ m.primeFactors, (1 - (p : ℝ) ^ (-ε))⁻¹ := by
  classical
  have hlt : ∀ {p : ℕ}, p.Prime → ‖rpowNegHom ε p‖ < 1 := by
    intro p hp
    rw [rpowNegHom_apply, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast hp.one_lt) (by linarith)
  have H := (EulerProduct.summable_and_hasSum_factoredNumbers_prod_filter_prime_geometric
    hlt m.primeFactors).2
  have hfilt : m.primeFactors.filter Nat.Prime = m.primeFactors :=
    filter_true_of_mem fun p hp ↦ Nat.prime_of_mem_primeFactors hp
  rw [hfilt] at H
  have hmem : ∀ n ∈ S, n ∈ Nat.factoredNumbers m.primeFactors := by
    intro n hn
    refine ⟨(hS n hn).1, fun p hp ↦ (hS n hn).2 ?_⟩
    rw [Nat.mem_primeFactors]
    exact ⟨Nat.prime_of_mem_primeFactorsList hp, Nat.dvd_of_mem_primeFactorsList hp, (hS n hn).1⟩
  have := sum_le_hasSum (S.subtype (· ∈ Nat.factoredNumbers m.primeFactors))
    (fun i _ ↦ by rw [rpowNegHom_apply]; positivity) H
  rw [sum_subtype_of_mem (fun n ↦ rpowNegHom ε n) hmem] at this
  simpa only [rpowNegHom_apply, map_natCast] using this
