-- Prove2me | solution 1 for ThreePrimes.gDiv_mul_moebius_eq_ram
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T17:26:13.723765+00:00
-- url     : https://prove2.me/submissions/1b8500db-1407-42b8-83a2-3eaffb72f311

import Mathlib
import Definitions.hex_c3.hex_6c.Def_TP_ThreePrimes_SingularSeries
import Theorems.hex_61.hex_fb.Thm_ThreePrimes_ram_eq_sum_divisors

section
open Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius

namespace ThreePrimes

theorem gDiv_apply (N d : ℕ) : gDiv N d = if d ≠ 0 ∧ d ∣ N then (d : ℝ) else 0 := rfl

end ThreePrimes
end

open Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius
open ThreePrimes
theorem solution {q : ℕ} (hq : 0 < q) (N : ℕ) :
    (((gDiv N * (μ : ArithmeticFunction ℝ)) q : ℝ) : ℂ) = ram q (-(N : ℤ)) := by
  rw [ram_eq_sum_divisors hq, mul_apply,
    Nat.sum_divisorsAntidiagonal (fun a b ↦ gDiv N a * (μ : ArithmeticFunction ℝ) b), sum_filter]
  push_cast
  refine sum_congr rfl fun d hd ↦ ?_
  have hd0 : d ≠ 0 := Nat.ne_of_gt (Nat.pos_of_mem_divisors hd)
  simp only [gDiv_apply, intCoe_apply, Int.dvd_neg, Int.natCast_dvd_natCast]
  by_cases h : d ∣ N
  · simp [h, hd0]
  · simp [h]
