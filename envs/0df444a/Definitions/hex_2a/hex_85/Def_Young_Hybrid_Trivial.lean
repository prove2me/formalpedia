-- Prove2me | Definitions.hex_2a.hex_85.Def_Young_Hybrid_Trivial
-- name    : Young_Hybrid_Trivial
-- status  : Definition
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T18:26:43.703276+00:00
-- url     : https://prove2.me/theorems/2a857419-11ca-5c35-a6b1-8a821f023326
-- title:
--   Young hybrid large sieve: Trivial definitions
-- statement:
--   Definitions for module `Trivial` of the Lean formalisation of M. P. Young, *The large sieve for self-dual Eisenstein series of varying levels*, Acta Arith. (2024), arXiv:2208.03358.
--
--   This bundle declares:
--
--   - `Young.Hybrid.eit`: $e(t, n) = e^{i t log n} = n^{it}$.
--   - `Young.Hybrid.pairsLo`: The two halves of $pairs N$: $b \le  \sqrtN$ and $b > \sqrtN$.
--   - `Young.Hybrid.pairsHi`
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/ErdosMath/blob/b9d9c892bce11f252b6192f50257446213319f31/Young/Young/Hybrid/Trivial.lean

/-
Copyright 2026 Rasmus Rahbek Østergaard and contributors. Licensed under the Apache License 2.0.
-/
import Definitions.hex_20.hex_86.Def_EH_LargeSieve
import Definitions.hex_bb.hex_fa.Def_Young_Hybrid_Discrete
import Definitions.hex_d9.hex_51.Def_Young_Hybrid_Gaussian
import Definitions.hex_2b.hex_d0.Def_Young_Hybrid_HybridSieve
import Definitions.hex_cb.hex_ee.Def_Young_Hybrid_Statement
import Mathlib

/-!
# Young's trivial bound (1.5)

`Δ(Q, k, T, N) ≤ 6200 (1 + log N)(1 + log T)(Q²kT√N + N)` (`trivial_bound`).

Split the pairs `(a, b)` according to `b ≤ √N` or `b > √N` (then `a < √N`). In the first part,
`∑_{a,b} α_{a,b} λ(a, b) = ∑_{b ≤ √N} \bar{ψ(b)} b^{−it} ∑_{a ≤ N/b} α_{a,b} ψ(a) a^{it}`; Cauchy–Schwarz
with weights `1/b`, `b` and the hybrid large sieve (`hybridLargeSieve`) for each inner sum, of
length `N/b`, give `(∑_{b ≤ √N} 1/b) ∑_b b (Q²kT + N/b) ∑_a |α_{a,b}|²`. The second part is the same
with `a` and `b` exchanged (and `α` conjugated).
-/

open Finset MeasureTheory

namespace Young.Hybrid

variable {Q k : ℕ}













/-! ### The pointwise split -/

/-- `e(t, n) = e^{i t log n} = n^{it}`. -/
noncomputable def eit (t : ℝ) (n : ℕ) : ℂ := Complex.exp ((t * Real.log n : ℝ) * Complex.I)







/-- The two halves of `pairs N`: `b ≤ √N` and `b > √N`. -/
noncomputable def pairsLo (N : ℝ) : Finset (ℕ × ℕ) :=
  (pairs N).filter fun p ↦ ((p.2 : ℕ) : ℝ) ^ 2 ≤ N

noncomputable def pairsHi (N : ℝ) : Finset (ℕ × ℕ) :=
  (pairs N).filter fun p ↦ ¬ ((p.2 : ℕ) : ℝ) ^ 2 ≤ N









/-! ### The trivial bound -/













end Young.Hybrid


