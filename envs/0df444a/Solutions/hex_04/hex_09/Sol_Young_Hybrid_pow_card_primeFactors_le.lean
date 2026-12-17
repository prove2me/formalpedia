-- Prove2me | solution 1 for Young.Hybrid.pow_card_primeFactors_le
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T16:57:47.315168+00:00
-- url     : https://prove2.me/submissions/937db71f-8515-47bc-a58c-f047cb30ac61

/-
Copyright 2026 Rasmus Rahbek Østergaard and contributors. Licensed under the Apache License 2.0.
-/
import Definitions.hex_f6.hex_ea.Def_Young_Hybrid_ZSeries
import Mathlib

/-!
# The Dirichlet series of Lemma 5.1 (blueprint, stage 4)

For `c, d ≥ 1` the blueprint's series is
`Z_{c,d}(s) = ∑_{m ∣ c^∞} ∑_{(n, cd) = 1} (n/φ(n)) (mn)^{-s}`.
Its coefficient at `n` depends only on the primes of `n`: a prime `p ∣ c` contributes `1`, a prime
`p ∣ d` with `p ∤ c` kills the term, and any other prime contributes `p/(p-1)`. So the coefficient
is `zCoef c d = ∏_{p ∣ n} g(p)`, a multiplicative function.

With `e_p(s) = 1 + p^{-s}/(p-1)` (this is the blueprint's `1 + p^{-1-s}/(1-p^{-1})`):

* `zSeries_hasSum`: for `Re s > 1`, `∑ zCoef c d n n^{-s} = ζ(s) P(s) ν_c(s) δ_d(s)`, where
  `P(s) = ∏_p e_p(s)`, `ν_c(s) = ∏_{p ∣ c} e_p(s)⁻¹` and
  `δ_d(s) = ∏_{p ∣ d, p ∤ c} (1 - p^{-s}) e_p(s)⁻¹`.
* `differentiableOn_eProd`: `P` is holomorphic on `Re s > 0`, so `zCont c d = ζ P ν_c δ_d` is
  holomorphic on `Re s > 0` except at `s = 1` (`differentiableAt_zCont`).
* `tendsto_zCont_residue`: `(s - 1) zCont c d s → P(1) ν_c(1) δ_d(1)` as `s → 1`.
* `eProd_one`: `P(1) = ∏_p (1 + 1/(p(p-1))) = ζ(2)ζ(3)/ζ(6)`.
* Bounds on `Re s ≥ ε`: `norm_eProd_le` (`|P(s)| ≤ C_ε`), `norm_nuFac_le` (`|ν_c(s)| ≤ C_ε c^ε`)
  and `norm_deltaFac_le` (`|δ_d(s)| ≤ C_ε d^ε`).
-/

open Finset Complex Filter Topology

namespace Young.Hybrid

/-! ### `B^{ω(n)} ≪_ε n^ε` -/



/-! ### The local factor `e_p(s)` -/





















/-! ### The Euler product `P(s) = ∏_p e_p(s)` -/



















/-! ### The coefficients and the finite correction factors -/









































/-! ### Holomorphy and the residue at `s = 1` -/











/-! ### The residue constant `P(1) = ζ(2)ζ(3)/ζ(6)` -/







/-! ### Bounds for the correction factors on `Re s ≥ ε` -/





/-! ### `ζ` on the strip `Re s > 0`: `ζ(s) = 1/(s-1) + 1 - s ∫_1^∞ {t} t^{-s-1} dt` -/

open MeasureTheory Set

























end Young.Hybrid



open Finset Complex Filter Topology
open Young
open Young.Hybrid

/-- For `B ≥ 1` and `ε > 0`, `B^{ω(n)} ≤ K n^ε` for all `n ≠ 0`. -/
theorem solution {B ε : ℝ} (hB : 1 ≤ B) (hε : 0 < ε) :
    ∃ K : ℝ, 0 < K ∧ ∀ n : ℕ, n ≠ 0 → B ^ n.primeFactors.card ≤ K * (n : ℝ) ^ ε := by
  set N : ℕ := ⌈B ^ (1 / ε)⌉₊
  refine ⟨B ^ N, by positivity, fun n hn ↦ ?_⟩
  have hsplit := (card_filter_add_card_filter_not (s := n.primeFactors) (· < N)).symm
  rw [hsplit, pow_add]
  have h1 : B ^ (n.primeFactors.filter (· < N)).card ≤ B ^ N := by
    refine pow_le_pow_right₀ hB ?_
    calc (n.primeFactors.filter (· < N)).card ≤ (range N).card :=
          card_le_card fun p hp ↦ mem_range.2 (mem_filter.1 hp).2
      _ = N := card_range N
  have h2 : B ^ (n.primeFactors.filter (¬ · < N)).card ≤ (n : ℝ) ^ ε := by
    rw [← prod_const]
    calc ∏ _p ∈ n.primeFactors.filter (¬ · < N), B
        ≤ ∏ p ∈ n.primeFactors.filter (¬ · < N), (p : ℝ) ^ ε := by
          refine Finset.prod_le_prod (fun _ _ ↦ by linarith) fun p hp ↦ ?_
          have hpN : (N : ℝ) ≤ p := by exact_mod_cast not_lt.1 (mem_filter.1 hp).2
          have hBN : B ^ (1 / ε) ≤ p := (Nat.le_ceil _).trans hpN
          calc B = (B ^ (1 / ε)) ^ ε := by
                rw [← Real.rpow_mul (by linarith), one_div, inv_mul_cancel₀ hε.ne', Real.rpow_one]
            _ ≤ (p : ℝ) ^ ε := Real.rpow_le_rpow (by positivity) hBN hε.le
      _ = (∏ p ∈ n.primeFactors.filter (¬ · < N), (p : ℝ)) ^ ε :=
          Real.finsetProd_rpow _ _ (fun _ _ ↦ by positivity) ε
      _ ≤ (n : ℝ) ^ ε := by
          refine Real.rpow_le_rpow (by positivity) ?_ hε.le
          have hdvd : ∏ p ∈ n.primeFactors.filter (¬ · < N), p ∣ n :=
            (prod_dvd_prod_of_subset _ _ _ (filter_subset _ _)).trans (Nat.prod_primeFactors_dvd n)
          rw [← Nat.cast_prod]
          exact_mod_cast Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hdvd
  calc B ^ (n.primeFactors.filter (· < N)).card * B ^ (n.primeFactors.filter (¬ · < N)).card
      ≤ B ^ N * (n : ℝ) ^ ε :=
        mul_le_mul h1 h2 (by positivity) (by positivity)
