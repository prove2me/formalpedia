-- Prove2me | solution 1 for Young.Hybrid.rpow_le_sq_of_le
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T16:46:40.774495+00:00
-- url     : https://prove2.me/submissions/3aea80d3-0095-49d6-8a22-ef86bd468592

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

theorem solution {x y e : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (hy : 1 ≤ y) (he0 : 0 ≤ e)
    (he2 : e ≤ 2) : x ^ e ≤ y ^ 2 := by
  calc x ^ e ≤ y ^ e := Real.rpow_le_rpow hx hxy he0
    _ ≤ y ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hy he2
    _ = y ^ 2 := Real.rpow_two y
