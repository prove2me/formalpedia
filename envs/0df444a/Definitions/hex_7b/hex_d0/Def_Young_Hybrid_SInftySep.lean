-- Prove2me | Definitions.hex_7b.hex_d0.Def_Young_Hybrid_SInftySep
-- name    : Young_Hybrid_SInftySep
-- status  : Definition
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T16:46:35.668784+00:00
-- url     : https://prove2.me/theorems/7bd0b476-c3a3-53e0-a387-f389561718b1
-- title:
--   Young hybrid large sieve: SInftySep definitions
-- statement:
--   Definitions for module `SInftySep` of the Lean formalisation of M. P. Young, *The large sieve for self-dual Eisenstein series of varying levels*, Acta Arith. (2024), arXiv:2208.03358.
--
--   This bundle declares:
--
--   - `Young.Hybrid.phase`: The phase $e(\theta ) = exp(2\pi i\theta )$.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/ErdosMath/blob/b193a61cf816dd758b6a55b000b3be0569e3005a/Young/Young/Hybrid/SInftySep.lean

/-
Copyright 2026 Rasmus Rahbek Østergaard and contributors. Licensed under the Apache License 2.0.
-/
import Definitions.hex_20.hex_86.Def_EH_LargeSieve
import Definitions.hex_d3.hex_d8.Def_Young_Hybrid_Bootstrap
import Definitions.hex_fd.hex_50.Def_Young_Hybrid_CharDetect
import Definitions.hex_f6.hex_9b.Def_Young_Hybrid_Characters
import Definitions.hex_39.hex_73.Def_Young_Hybrid_ConductorSplit
import Definitions.hex_24.hex_2e.Def_Young_Hybrid_Delta2
import Definitions.hex_35.hex_1b.Def_Young_Hybrid_DeltaSep
import Definitions.hex_bb.hex_fa.Def_Young_Hybrid_Discrete
import Definitions.hex_36.hex_b3.Def_Young_Hybrid_Duality
import Definitions.hex_bd.hex_fd.Def_Young_Hybrid_DyadicPartition
import Definitions.hex_d9.hex_51.Def_Young_Hybrid_Gaussian
import Definitions.hex_9d.hex_07.Def_Young_Hybrid_GcdParam
import Definitions.hex_2b.hex_d0.Def_Young_Hybrid_HybridSieve
import Definitions.hex_ca.hex_40.Def_Young_Hybrid_Lemma54
import Definitions.hex_ce.hex_b9.Def_Young_Hybrid_MellinShift
import Definitions.hex_12.hex_13.Def_Young_Hybrid_MonoN
import Definitions.hex_a5.hex_02.Def_Young_Hybrid_MonoQ
import Definitions.hex_e3.hex_27.Def_Young_Hybrid_Norm
import Definitions.hex_0f.hex_e8.Def_Young_Hybrid_PrimeBlock
import Definitions.hex_fc.hex_57.Def_Young_Hybrid_Prop53Bound
import Definitions.hex_87.hex_f8.Def_Young_Hybrid_Prop53Chars
import Definitions.hex_b0.hex_f8.Def_Young_Hybrid_Prop53Expand
import Definitions.hex_5e.hex_7c.Def_Young_Hybrid_Prop53Regroup
import Definitions.hex_15.hex_24.Def_Young_Hybrid_Prop53Sep
import Definitions.hex_7e.hex_d8.Def_Young_Hybrid_Prop53Shift
import Definitions.hex_0d.hex_34.Def_Young_Hybrid_Reduction
import Definitions.hex_ff.hex_34.Def_Young_Hybrid_SInfty
import Definitions.hex_32.hex_fa.Def_Young_Hybrid_SInftyDetect
import Definitions.hex_64.hex_d3.Def_Young_Hybrid_SInftyDual
import Definitions.hex_85.hex_5f.Def_Young_Hybrid_SInftyLine
import Definitions.hex_b2.hex_96.Def_Young_Hybrid_SInftyMainShift
import Definitions.hex_04.hex_fe.Def_Young_Hybrid_SInftyPrim
import Definitions.hex_f8.hex_1c.Def_Young_Hybrid_SInftyReduce
import Definitions.hex_26.hex_94.Def_Young_Hybrid_Separation
import Definitions.hex_f1.hex_dd.Def_Young_Hybrid_SmoothWeight
import Definitions.hex_cb.hex_ee.Def_Young_Hybrid_Statement
import Definitions.hex_2a.hex_85.Def_Young_Hybrid_Trivial
import Definitions.hex_0f.hex_74.Def_Young_Hybrid_WHatDecay
import Definitions.hex_f6.hex_ea.Def_Young_Hybrid_ZSeries
import Mathlib

/-!
# Separation of the joint weight (blueprint, Lemma 5.2′ applied, Prop. 5.5 Step 8)

In the shifted part of `O₊`, the pair `(u, v)` is coupled, apart from characters and `ŵ`, only
through `ω₀(D/V) D^{s−1}`, `D = m₁ − m₂`. With a second dyadic weight `ω₀(m₂/M)` this is
`V^{s−1} f_s(z)` at the point `z = ptSep(M, V, m₁, m₂)`, where `f_s = fSep ω₀ ω₀ (V/M) s`
(`kernel_eq_fSep`). By Fourier inversion `f_s(z) = ∫ e(⟨w, z⟩) f̂_s(w) dw`, and the phase
`e(⟨w, z⟩)` splits as `c(w) · φ_w(u) · \bar{φ'_w(v)}` with unimodular `φ_w, φ'_w` when
`m₁ = u₁v₂`, `m₂ = v₁u₂` (`fourierChar_inner_ptSep`). So for each `w` the `(u, v)`-sum is a bilinear
form in the twisted coefficients `A_u φ_w(u)` and `A_v φ'_w(v)`, which have the same norms.
-/

open Finset Complex Real MeasureTheory
open scoped FourierTransform

namespace Young.Hybrid



/-- The phase `e(θ) = exp(2πiθ)`. -/
noncomputable def phase (θ : ℝ) : ℂ := Complex.exp (2 * π * θ * I)











end Young.Hybrid


