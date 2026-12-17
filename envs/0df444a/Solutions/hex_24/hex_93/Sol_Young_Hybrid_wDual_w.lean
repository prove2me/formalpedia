-- Prove2me | solution 1 for Young.Hybrid.wDual_w
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T16:46:58.955733+00:00
-- url     : https://prove2.me/submissions/1964cd78-4aa9-43fc-8c3d-504b5bfb13e2

/-
Copyright 2026 Rasmus Rahbek Østergaard and contributors. Licensed under the Apache License 2.0.
-/
import Definitions.hex_20.hex_86.Def_EH_LargeSieve
import Definitions.hex_d3.hex_d8.Def_Young_Hybrid_Bootstrap
import Definitions.hex_f6.hex_9b.Def_Young_Hybrid_Characters
import Definitions.hex_39.hex_73.Def_Young_Hybrid_ConductorSplit
import Definitions.hex_24.hex_2e.Def_Young_Hybrid_Delta2
import Definitions.hex_bb.hex_fa.Def_Young_Hybrid_Discrete
import Definitions.hex_36.hex_b3.Def_Young_Hybrid_Duality
import Definitions.hex_d9.hex_51.Def_Young_Hybrid_Gaussian
import Definitions.hex_9d.hex_07.Def_Young_Hybrid_GcdParam
import Definitions.hex_2b.hex_d0.Def_Young_Hybrid_HybridSieve
import Definitions.hex_ca.hex_40.Def_Young_Hybrid_Lemma54
import Definitions.hex_12.hex_13.Def_Young_Hybrid_MonoN
import Definitions.hex_a5.hex_02.Def_Young_Hybrid_MonoQ
import Definitions.hex_e3.hex_27.Def_Young_Hybrid_Norm
import Definitions.hex_0f.hex_e8.Def_Young_Hybrid_PrimeBlock
import Definitions.hex_0d.hex_34.Def_Young_Hybrid_Reduction
import Definitions.hex_ff.hex_34.Def_Young_Hybrid_SInfty
import Definitions.hex_32.hex_fa.Def_Young_Hybrid_SInftyDetect
import Definitions.hex_64.hex_d3.Def_Young_Hybrid_SInftyDual
import Definitions.hex_f1.hex_dd.Def_Young_Hybrid_SmoothWeight
import Definitions.hex_cb.hex_ee.Def_Young_Hybrid_Statement
import Definitions.hex_2a.hex_85.Def_Young_Hybrid_Trivial
import Definitions.hex_0f.hex_74.Def_Young_Hybrid_WHatDecay
import Mathlib

/-!
# The dual weight (blueprint, Prop. 5.5, Step 7)

In `O₊` the modulus sum enters as `(D/kr) w(D/(krQ))`, a function of `1/r`. To reuse the Mellin
machinery of Prop. 5.3 (`mellin_shift`), which handles `∑ a_n w(n/X)`, we pass to the dual weight
`w^♯(t) = w(1/(2t)) / t²`. It is again an admissible weight (`YWeight`), and
`w(a/n) · a/n² = w^♯(n/(2a)) / (4a)` (`w_div_mul_eq_dual`).
-/

open Finset

namespace Young.Hybrid













end Young.Hybrid



open Finset
open Young
open Young.Hybrid

theorem solution (w : YWeight) (t : ℝ) : (wDual w).w t = w.w (1 / (2 * t)) / t ^ 2 := rfl
