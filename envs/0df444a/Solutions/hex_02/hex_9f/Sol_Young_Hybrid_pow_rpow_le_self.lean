-- Prove2me | solution 1 for Young.Hybrid.pow_rpow_le_self
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T16:46:41.38771+00:00
-- url     : https://prove2.me/submissions/603ca198-370a-44ed-9059-5a0d0feb4e84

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

/-- `(V^n)^η ≤ V` when `nη ≤ 1` and `V ≥ 1`. -/
theorem solution {V η : ℝ} (hV : 1 ≤ V) (hη : 0 ≤ η) {n : ℕ} (hn : n * η ≤ 1) :
    (V ^ n) ^ η ≤ V := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
  calc V ^ ((n : ℝ) * η) ≤ V ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hV hn
    _ = V := Real.rpow_one V
