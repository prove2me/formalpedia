-- Prove2me | solution 1 for ThreePrimes.threePrimes_of_R_lower
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T17:26:13.772774+00:00
-- url     : https://prove2.me/submissions/5b153070-5e15-4427-b843-4ab9aa3931c4

import Mathlib
import Definitions.hex_94.hex_fc.Def_TP_ThreePrimes_Reduction
import Theorems.hex_c0.hex_20.Thm_ThreePrimes_R_le_of_no_prime_triple
import Theorems.hex_b5.hex_1d.Thm_ThreePrimes_natLog_two_le
import Theorems.hex_5f.hex_69.Thm_ThreePrimes_eventually_log_pow_le_sqrt

section
open Finset ArithmeticFunction Filter Asymptotics

namespace ThreePrimes

/-- `Nat.sqrt N ≤ √N`. -/
theorem natSqrt_le_sqrt (N : ℕ) : (Nat.sqrt N : ℝ) ≤ Real.sqrt N := by
  apply Real.le_sqrt_of_sq_le
  exact_mod_cast Nat.sqrt_le' N

end ThreePrimes
end

open Finset ArithmeticFunction Filter Asymptotics
open ThreePrimes
theorem solution
    (h : ∃ c > (0 : ℝ), ∃ N₀ : ℕ, ∀ N ≥ N₀, Odd N → c * (N : ℝ) ^ 2 ≤ R N) :
    ThreePrimesStatement := by
  obtain ⟨c, hc, N₀, hN₀⟩ := h
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.1
    ((eventually_log_pow_le_sqrt (ε := c / 2) (by positivity)).and (eventually_ge_atTop 1))
  refine ⟨max N₀ N₁, fun N hN hodd ↦ ?_⟩
  by_contra hno
  obtain ⟨hlog, hN1⟩ := hN₁ N (le_of_max_le_right hN)
  have hR := hN₀ N (le_of_max_le_left hN) hodd
  have hle := R_le_of_no_prime_triple N hno
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN1
  have hL : 0 ≤ Real.log N := Real.log_natCast_nonneg N
  have hs := natSqrt_le_sqrt N
  have hl := natLog_two_le N
  have hsq : Real.sqrt N * Real.sqrt N = N := Real.mul_self_sqrt hNpos.le
  have hsqrt0 : 0 ≤ Real.sqrt N := Real.sqrt_nonneg _
  push_cast at hle
  -- R(N) ≤ 3 √N (2 log N) N (log N)^3 = 6 (log N)^4 · √N · N ≤ (c/2) N²
  have h1 : (Nat.sqrt N : ℝ) * Nat.log 2 N ≤ Real.sqrt N * (2 * Real.log N) :=
    mul_le_mul hs hl (by positivity) hsqrt0
  have h2 : R N ≤ 3 * (Real.sqrt N * (2 * Real.log N) * N) * Real.log N ^ 3 := by
    refine hle.trans ?_
    gcongr
  have h3 : 3 * (Real.sqrt N * (2 * Real.log N) * N) * Real.log N ^ 3 =
      (6 * Real.log N ^ 4) * (Real.sqrt N * N) := by ring
  have h4 : (6 * Real.log N ^ 4) * (Real.sqrt N * N) ≤ (c / 2 * Real.sqrt N) * (Real.sqrt N * N) :=
    mul_le_mul_of_nonneg_right hlog (by positivity)
  have h5 : (c / 2 * Real.sqrt N) * (Real.sqrt N * N) = c / 2 * N ^ 2 := by
    rw [show (c / 2 * Real.sqrt N) * (Real.sqrt N * N) = c / 2 * (Real.sqrt N * Real.sqrt N) * N
      by ring, hsq]
    ring
  have : c * (N : ℝ) ^ 2 ≤ c / 2 * N ^ 2 := by linarith
  have hN2 : (0 : ℝ) < (N : ℝ) ^ 2 := by positivity
  nlinarith [mul_pos hc hN2]
