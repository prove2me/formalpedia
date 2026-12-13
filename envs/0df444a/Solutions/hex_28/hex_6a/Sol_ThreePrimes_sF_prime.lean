-- Prove2me | solution 1 for ThreePrimes.sF_prime
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T17:20:30.498812+00:00
-- url     : https://prove2.me/submissions/4a679662-7835-45b9-a66a-915f4750e116

import Mathlib
import Definitions.hex_c3.hex_6c.Def_TP_ThreePrimes_SingularSeries

section
open Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius

namespace ThreePrimes

theorem gDiv_apply (N d : ℕ) : gDiv N d = if d ≠ 0 ∧ d ∣ N then (d : ℝ) else 0 := rfl

theorem invTot3_apply (n : ℕ) : invTot3 n = ((n.totient : ℝ) ^ 3)⁻¹ := rfl

theorem sF_apply (N q : ℕ) :
    sF N q = (μ q : ℝ) * (gDiv N * (μ : ArithmeticFunction ℝ)) q * ((q.totient : ℝ) ^ 3)⁻¹ := by
  simp [sF, pmul_apply, invTot3_apply]

end ThreePrimes
end

open Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius
open ThreePrimes
theorem solution {p : ℕ} (hp : p.Prime) (N : ℕ) :
    sF N p = (1 - if p ∣ N then (p : ℝ) else 0) / ((p : ℝ) - 1) ^ 3 := by
  have hp1 : (1 : ℕ) ≠ p := hp.one_lt.ne
  rw [sF_apply, mul_apply, Nat.sum_divisorsAntidiagonal
    (fun a b ↦ gDiv N a * (μ : ArithmeticFunction ℝ) b), hp.divisors, sum_pair hp1,
    Nat.totient_prime hp]
  simp only [intCoe_apply, moebius_apply_prime hp, Nat.div_one, Nat.div_self hp.pos,
    moebius_apply_one, gDiv_apply]
  have : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by
    rw [Nat.cast_sub hp.one_lt.le]; simp
  rw [this]
  have hp0 : p ≠ 0 := hp.ne_zero
  by_cases h : p ∣ N
  · simp [h, hp0]
    field_simp
    ring
  · simp [h, hp0]
