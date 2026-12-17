-- Prove2me | Definitions.hex_e5.hex_2e.Def_Young_Hybrid_LFunGrowth
-- name    : Young_Hybrid_LFunGrowth
-- status  : Definition
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T15:54:21.157104+00:00
-- url     : https://prove2.me/theorems/e52e384e-257f-5996-b849-21d42686752b
-- title:
--   Young hybrid large sieve: LFunGrowth definitions
-- statement:
--   Definitions for module `LFunGrowth` of the Lean formalisation of M. P. Young, *The large sieve for self-dual Eisenstein series of varying levels*, Acta Arith. (2024), arXiv:2208.03358.
--
--   This bundle declares:
--
--   - `Young.Hybrid.pS`: $S(n) = Σ_{k=1}^n f(k)$.
--   - `Young.Hybrid.pc0`: $c_0 = (1/N) Σ_{j=1}^N S(j)$.
--   - `Young.Hybrid.pT`: $T(n) = Σ_{j=1}^n (S(j) - c_0)$.
--   - `Young.Hybrid.npow`: $n^{-s}$.
--   - `Young.Hybrid.dd`: The second difference $n^{-s} - 2(n+1)^{-s} + (n+2)^{-s}$.
--   - `Young.Hybrid.pT'`: $T'(m) = T(m - 1)$ for $m \ge  1$ and $0$ at $m = 0$.
--   - `Young.Hybrid.pG`: The continuation $c_0 + Σ T(n) (n^{-s} - 2(n+1)^{-s} + (n+2)^{-s})$.
--   - `Young.Hybrid.etaF`: The coefficients $(-1)^{n+1}$ of $\eta $.
--   - `Young.Hybrid.slitW`: The slit domain ${Re s > -1} \ [1, \infty )$, star-shaped about $0$.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/ErdosMath/blob/b193a61cf816dd758b6a55b000b3be0569e3005a/Young/Young/Hybrid/LFunGrowth.lean

/-
Copyright 2026 Rasmus Rahbek Østergaard and contributors. Licensed under the Apache License 2.0.
-/
import Definitions.hex_eb.hex_58.Def_Young_Hybrid_GammaFactor
import Definitions.hex_62.hex_ba.Def_Young_Hybrid_GammaRatio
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



/-- `S(n) = Σ_{k=1}^n f(k)`. -/
def pS (n : ℕ) : ℂ := ∑ k ∈ range n, f (k + 1)

/-- `c₀ = (1/N) Σ_{j=1}^N S(j)`. -/
noncomputable def pc0 (N : ℕ) : ℂ := (∑ j ∈ range N, pS f (j + 1)) / N

/-- `T(n) = Σ_{j=1}^n (S(j) - c₀)`. -/
noncomputable def pT (N n : ℕ) : ℂ := ∑ j ∈ range n, (pS f (j + 1) - pc0 f N)

variable {f}









end Periodic

/-! ### The second summation by parts -/

/-- `n^{-s}`. -/
noncomputable def npow (s : ℂ) (n : ℕ) : ℂ := (n : ℂ) ^ (-s)

/-- The second difference `n^{-s} - 2(n+1)^{-s} + (n+2)^{-s}`. -/
noncomputable def dd (s : ℂ) (n : ℕ) : ℂ := npow s n - 2 * npow s (n + 1) + npow s (n + 2)





variable {f : ℕ → ℂ}







/-- `T'(m) = T(m - 1)` for `m ≥ 1` and `0` at `m = 0`. -/
noncomputable def pT' (f : ℕ → ℂ) (N : ℕ) : ℕ → ℂ
  | 0 => 0
  | m + 1 => pT f N m





/-! ### The second difference is small -/







/-! ### The continuation and its growth -/

/-- The continuation `c₀ + Σ T(n) (n^{-s} - 2(n+1)^{-s} + (n+2)^{-s})`. -/
noncomputable def pG (f : ℕ → ℂ) (N : ℕ) (s : ℂ) : ℂ := pc0 f N + ∑' n, pT f N n * dd s n











/-! ### Dirichlet `L`-functions -/





/-! ### The Riemann zeta function, through `η(s) = (1 - 2^{1-s}) ζ(s)` -/

/-- The coefficients `(-1)^{n+1}` of `η`. -/
def etaF (n : ℕ) : ℂ := (-1) ^ (n + 1)



/-- The slit domain `{Re s > -1} \ [1, ∞)`, star-shaped about `0`. -/
def slitW : Set ℂ := {s | -1 < s.re} \ {s | s.im = 0 ∧ 1 ≤ s.re}









end Young.Hybrid


