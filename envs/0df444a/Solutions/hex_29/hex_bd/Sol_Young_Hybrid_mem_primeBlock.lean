-- Prove2me | solution 1 for Young.Hybrid.mem_primeBlock
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T18:41:28.084751+00:00
-- url     : https://prove2.me/submissions/0e4f42fa-3199-4cb7-b126-f4eaaa0058d6

/-
Copyright 2026 Rasmus Rahbek Østergaard and contributors. Licensed under the Apache License 2.0.
-/
import Definitions.hex_0f.hex_e8.Def_Young_Hybrid_PrimeBlock
import Mathlib

/-!
# Many primes in `(P, 8P]` not dividing `k`

From Chebyshev's bounds in Mathlib (`Chebyshev.theta_ge'`, `Chebyshev.theta_le_log4_mul_x`):
for `P ≥ 2^20`, the primes `p ∈ (P, 8P]` with `p ∤ k` satisfy
`#{p} · log P ≥ (P - log k)/2` (`card_primeBlock_mul_log_ge`).
-/

open Finset Real

namespace Young.Hybrid













end Young.Hybrid



open Finset Real
open Young
open Young.Hybrid

theorem solution {P : ℝ} (hP : 0 ≤ P) {k p : ℕ} (hp : p ∈ primeBlock P k) :
    p.Prime ∧ ¬ p ∣ k ∧ P < p ∧ (p : ℝ) ≤ 8 * P := by
  unfold primeBlock at hp
  rw [mem_filter, mem_Ioc] at hp
  refine ⟨hp.2.1, hp.2.2, ?_, ?_⟩
  · have := Nat.lt_floor_add_one P
    have h : (⌊P⌋₊ : ℝ) + 1 ≤ p := by exact_mod_cast hp.1.1
    linarith
  · exact (Nat.le_floor_iff (by positivity)).1 hp.1.2
