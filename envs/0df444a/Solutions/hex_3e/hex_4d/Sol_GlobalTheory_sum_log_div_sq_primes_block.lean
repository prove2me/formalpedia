-- Prove2me | solution 1 for GlobalTheory.sum_log_div_sq_primes_block
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T13:33:49.191229+00:00
-- url     : https://prove2.me/submissions/8678c47e-3327-4a99-a19e-cb639f209122

import Mathlib
import Definitions.hex_0b.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SumLogDivSqPrimesTail

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset
open GlobalTheory
namespace GlobalTheory
theorem _root_.solution (B : ℝ) (n : ℕ) (hB : 1 ≤ B) :
    ∑ p ∈ (range (n + 1)).filter (fun p : ℕ => (p.Prime ∧ B < (p : ℝ)) ∧ (p : ℝ) ≤ 2 * B),
      Real.log p / (p : ℝ) ^ 2 ≤ 2 * Real.log 4 / B := by
  have hB0 : 0 < B := by linarith
  calc ∑ p ∈ (range (n + 1)).filter (fun p : ℕ => (p.Prime ∧ B < (p : ℝ)) ∧ (p : ℝ) ≤ 2 * B),
        Real.log p / (p : ℝ) ^ 2
      ≤ ∑ p ∈ (range (n + 1)).filter (fun p : ℕ => (p.Prime ∧ B < (p : ℝ)) ∧ (p : ℝ) ≤ 2 * B),
        Real.log p / B ^ 2 := by
        refine Finset.sum_le_sum fun p hp => ?_
        obtain ⟨-, ⟨-, h2⟩, -⟩ := Finset.mem_filter.1 hp
        exact div_le_div_of_nonneg_left (Real.log_natCast_nonneg p) (by positivity)
          (pow_le_pow_left₀ hB0.le h2.le 2)
    _ = (∑ p ∈ (range (n + 1)).filter
          (fun p : ℕ => (p.Prime ∧ B < (p : ℝ)) ∧ (p : ℝ) ≤ 2 * B), Real.log p) / B ^ 2 := by
        rw [Finset.sum_div]
    _ ≤ Chebyshev.theta (2 * B) / B ^ 2 := by
        refine div_le_div_of_nonneg_right ?_ (by positivity)
        unfold Chebyshev.theta
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun p _ _ => Real.log_natCast_nonneg p
        intro p hp
        obtain ⟨-, ⟨h1, -⟩, h3⟩ := Finset.mem_filter.1 hp
        exact Finset.mem_filter.2 ⟨Finset.mem_Ioc.2 ⟨h1.pos, Nat.le_floor h3⟩, h1⟩
    _ ≤ Real.log 4 * (2 * B) / B ^ 2 :=
        div_le_div_of_nonneg_right (Chebyshev.theta_le_log4_mul_x (by positivity)) (by positivity)
    _ = 2 * Real.log 4 / B := by field_simp
end GlobalTheory
