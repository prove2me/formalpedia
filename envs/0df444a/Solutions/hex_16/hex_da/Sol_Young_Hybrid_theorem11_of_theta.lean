-- Prove2me | solution 1 for Young.Hybrid.theorem11_of_theta
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T18:55:14.087956+00:00
-- url     : https://prove2.me/submissions/70568a6e-879f-4148-9d8d-4f059c110ba5

/-
Copyright 2026 Rasmus Rahbek Østergaard and contributors. Licensed under the Apache License 2.0.
-/
import Definitions.hex_20.hex_86.Def_EH_LargeSieve
import Definitions.hex_d3.hex_d8.Def_Young_Hybrid_Bootstrap
import Definitions.hex_f6.hex_9b.Def_Young_Hybrid_Characters
import Definitions.hex_bb.hex_fa.Def_Young_Hybrid_Discrete
import Definitions.hex_36.hex_b3.Def_Young_Hybrid_Duality
import Definitions.hex_d9.hex_51.Def_Young_Hybrid_Gaussian
import Definitions.hex_2b.hex_d0.Def_Young_Hybrid_HybridSieve
import Definitions.hex_12.hex_13.Def_Young_Hybrid_MonoN
import Definitions.hex_a5.hex_02.Def_Young_Hybrid_MonoQ
import Definitions.hex_e3.hex_27.Def_Young_Hybrid_Norm
import Definitions.hex_0f.hex_e8.Def_Young_Hybrid_PrimeBlock
import Definitions.hex_cb.hex_ee.Def_Young_Hybrid_Statement
import Definitions.hex_2a.hex_85.Def_Young_Hybrid_Trivial
import Theorems.hex_2d.hex_42.Thm_Young_Hybrid_h1_of_h2
import Theorems.hex_2d.hex_f4.Thm_Young_Hybrid_h2_of_h1
import Theorems.hex_f1.hex_d9.Thm_Young_Hybrid_theorem11_of_props
import Mathlib

/-!
# Young's Propositions 2.5 and 2.6

* `h1_of_h2` (Proposition 2.6): Theorem 1.6 and `H2(e)` give `H1(2 - 1/e)`.
* `h2_of_h1` (Proposition 2.5): Theorem 1.5 and `H1(e)` give `H2(2 - 1/e)`.

In each, the main case (`Q²kT ≥ N^{2-1/e}`, resp. `N ≥ (Q²kT)^{2-1/e}`) is the theorem with
`Δ̄'` bounded by Lemma 2.4 (resp. 2.3); the other case is reduced to it by pushing `Q`
(resp. `N`) up with Lemma 2.2 (resp. 2.1).
-/

open Finset Real

namespace Young.Hybrid

variable {Θ : ThetaSel}











/-! ### Proposition 2.6 -/







/-! ### Proposition 2.5 -/













end Young.Hybrid



open Finset Real
open Young
open Young.Hybrid
variable {Θ : ThetaSel}

/-- **The bootstrap for a sub-family `Θ`.** If Theorems 1.5 and 1.6 hold for `Δ_Θ` (with the
full `\bar{Δ'}` on the right, as in Young's Section 5) and every bound `H1`, `H2` for `Δ_Θ`
transfers to `Δ`, then Theorem 1.1 holds. For `Θ = primΘ` the transfer is
`Δ ≤ ∑_{j ∣ k} Δ_prim(Q, j, T, N)` together with the divisor bound. -/
theorem solution (T15 : Theorem15' Θ) (T16 : Theorem16' Θ)
    (tr1 : ∀ e : ℝ, 1 ≤ e → e ≤ 2 → H1 Θ e → H1 allΘ e)
    (tr2 : ∀ e : ℝ, 1 ≤ e → e ≤ 2 → H2 Θ e → H2 allΘ e) : Theorem11 := by
  have hr : ∀ e : ℝ, 1 ≤ e → e ≤ 2 → 1 ≤ 2 - 1 / e ∧ 2 - 1 / e ≤ 2 := fun e he1 _ ↦ by
    have h0 : 0 < 1 / e := by positivity
    have h1 : 1 / e ≤ 1 := by rw [div_le_one (by linarith)]; exact he1
    constructor <;> linarith
  exact theorem11_of_props
    (fun e he1 he2 h ↦ tr2 _ (hr e he1 he2).1 (hr e he1 he2).2 (h2_of_h1 T15 he1 he2 h))
    (fun e he1 he2 h ↦ tr1 _ (hr e he1 he2).1 (hr e he1 he2).2 (h1_of_h2 T16 he1 he2 h))
