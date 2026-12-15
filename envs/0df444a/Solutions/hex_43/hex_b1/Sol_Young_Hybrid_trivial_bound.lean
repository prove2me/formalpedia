-- Prove2me | solution 1 for Young.Hybrid.trivial_bound
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T18:48:10.379631+00:00
-- url     : https://prove2.me/submissions/046976a2-e848-4b70-b273-26e6fdbc6df0

/-
Copyright 2026 Rasmus Rahbek Østergaard and contributors. Licensed under the Apache License 2.0.
-/
import Definitions.hex_20.hex_86.Def_EH_LargeSieve
import Definitions.hex_bb.hex_fa.Def_Young_Hybrid_Discrete
import Definitions.hex_d9.hex_51.Def_Young_Hybrid_Gaussian
import Definitions.hex_2b.hex_d0.Def_Young_Hybrid_HybridSieve
import Definitions.hex_cb.hex_ee.Def_Young_Hybrid_Statement
import Definitions.hex_2a.hex_85.Def_Young_Hybrid_Trivial
import Theorems.hex_80.hex_13.Thm_Young_Hybrid_trivial_bound_all
import Theorems.hex_e1.hex_9c.Thm_Young_Hybrid_youngSum_le_all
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





















/-! ### The trivial bound -/













end Young.Hybrid



open Finset MeasureTheory
open Young
open Young.Hybrid
variable {Q k : ℕ}

open scoped Classical in
/-- **Young's trivial bound (1.5)**:
`Δ_Θ(Q, k, T, N) ≤ 6200 (1 + log N)(1 + log T)(Q²kT√N + N)`. -/
theorem solution {Θ : ThetaSel} {Q T N : ℝ} {k : ℕ} (hQ : 1 ≤ Q) (hk : 1 ≤ k) (hT : 1 ≤ T)
    (hN : 1 ≤ N) :
    YoungBound Θ Q k T N
      (6200 * (1 + Real.log N) * (1 + Real.log T) * (Q ^ 2 * k * T * Real.sqrt N + N)) :=
  fun α ↦ (youngSum_le_all Θ Q k T N α).trans (trivial_bound_all hQ hk hT hN α)
