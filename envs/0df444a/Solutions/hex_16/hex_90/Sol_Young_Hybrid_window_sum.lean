-- Prove2me | solution 1 for Young.Hybrid.window_sum
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T16:41:40.979545+00:00
-- url     : https://prove2.me/submissions/47a064ca-0fd5-4a41-aa28-ca88b09a3ae7

/-
Copyright 2026 Rasmus Rahbek Østergaard and contributors. Licensed under the Apache License 2.0.
-/
import Definitions.hex_eb.hex_58.Def_Young_Hybrid_GammaFactor
import Definitions.hex_62.hex_ba.Def_Young_Hybrid_GammaRatio
import Definitions.hex_e5.hex_2e.Def_Young_Hybrid_LFunGrowth
import Definitions.hex_f6.hex_ea.Def_Young_Hybrid_ZSeries
import Mathlib

/-!
# Polynomial growth of Dirichlet series with periodic coefficients (Theorem 1.5, stage B)

Let `f : ℕ → ℂ` be `N`-periodic with `Σ_{k=1}^N f(k) = 0`. Write `S(n) = Σ_{k ≤ n} f(k)`,
`c₀ = (1/N) Σ_{j=1}^N S(j)` and `T(n) = Σ_{j ≤ n} (S(j) - c₀)`. Both `S` and `T` are periodic,
hence bounded. Summing by parts twice,
`Σ f(n) n^{-s} = c₀ + Σ_n T(n) (n^{-s} - 2(n+1)^{-s} + (n+2)^{-s})` for `Re s > 1`
(`LSeries_eq_c0_add`), and the right side is holomorphic on `Re s > -1`, where the second difference
is `≪ |s||s+1| n^{-Re s - 2}`. Hence the continuation is `≪ 1 + |s||s+1|` on `Re s ≥ -1/2`.
-/

open Finset Complex

namespace Young.Hybrid

section Periodic

variable {N : ℕ} (f : ℕ → ℂ)









variable {f}









end Periodic

/-! ### The second summation by parts -/









variable {f : ℕ → ℂ}













/-! ### The second difference is small -/







/-! ### The continuation and its growth -/













/-! ### Dirichlet `L`-functions -/





/-! ### The Riemann zeta function, through `η(s) = (1 - 2^{1-s}) ζ(s)` -/















end Young.Hybrid



open Finset Complex
open Young
open Young.Hybrid
variable {N : ℕ} (f : ℕ → ℂ)

/-- Sums over a window of length `N` of an `N`-periodic sequence do not depend on the window. -/
theorem solution {g : ℕ → ℂ} (hg : ∀ n, g (n + N) = g n) (n : ℕ) :
    ∑ k ∈ range N, g (n + k) = ∑ k ∈ range N, g k := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h1 := sum_range_succ' (fun k ↦ g (n + k)) N
    have h2 := sum_range_succ (fun k ↦ g (n + k)) N
    simp only [add_zero] at h1
    rw [← ih]
    have e : ∀ k, n + 1 + k = n + (k + 1) := fun k ↦ by ring
    simp_rw [e]
    rw [hg n] at h2
    exact add_right_cancel (h1.symm.trans h2)
