-- Prove2me | Definitions.hex_0f.hex_74.Def_Young_Hybrid_WHatDecay
-- name    : Young_Hybrid_WHatDecay
-- status  : Definition
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T15:52:45.167393+00:00
-- url     : https://prove2.me/theorems/0f74def8-43ab-5575-9861-b29d5d4040bf
-- title:
--   Young hybrid large sieve: WHatDecay definitions
-- statement:
--   Definitions for module `WHatDecay` of the Lean formalisation of M. P. Young, *The large sieve for self-dual Eisenstein series of varying levels*, Acta Arith. (2024), arXiv:2208.03358.
--
--   This bundle declares:
--
--   - `Young.Hybrid.wEven`: $h(u) = w(u) + w(-u)$, the even extension.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/ErdosMath/blob/b193a61cf816dd758b6a55b000b3be0569e3005a/Young/Young/Hybrid/WHatDecay.lean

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
import Definitions.hex_f1.hex_dd.Def_Young_Hybrid_SmoothWeight
import Definitions.hex_cb.hex_ee.Def_Young_Hybrid_Statement
import Definitions.hex_2a.hex_85.Def_Young_Hybrid_Trivial
import Mathlib

/-!
# Decay of the Fourier weight `W_T(L) = ∫ w(|t|/T) e^{itL} dt` (blueprint, Prop. 5.5, Step 5)

`norm_wHat_mul_pow_le`: for every `n` there is `C` with `|W_T(L)| |L|^n ≤ C T^{1-n}` for all
`T > 0` and `L`, that is `W_T(L) ≪_n T (1 + T|L|)^{-n}`. This is the paper's rapid decay of
`ŵ`, used to truncate `|log(m₁/m₂)| ≤ T^{-1} (QkTN)^ε` in `S_∞`.

The proof writes `w(|t|/T) = h(t/T)` with `h(u) = w(u) + w(-u)`, which is smooth because `w`
vanishes near `0`, and uses `𝓕(g^{(n)})(x) = (2πix)^n 𝓕g(x)` (`fourier_iteratedDeriv`).
-/

open MeasureTheory Complex FourierTransform
open scoped ContDiff

namespace Young.Hybrid

/-- `h(u) = w(u) + w(-u)`, the even extension. -/
noncomputable def wEven (w : YWeight) (u : ℝ) : ℂ := ((w.w u + w.w (-u) : ℝ) : ℂ)











end Young.Hybrid


