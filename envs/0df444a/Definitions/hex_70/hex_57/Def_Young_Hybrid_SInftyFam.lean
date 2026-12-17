-- Prove2me | Definitions.hex_70.hex_57.Def_Young_Hybrid_SInftyFam
-- name    : Young_Hybrid_SInftyFam
-- status  : Definition
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T16:53:59.36067+00:00
-- url     : https://prove2.me/theorems/705794e5-8d88-5431-b1c3-396c5d24d247
-- title:
--   Young hybrid large sieve: SInftyFam definitions
-- statement:
--   Definitions for module `SInftyFam` of the Lean formalisation of M. P. Young, *The large sieve for self-dual Eisenstein series of varying levels*, Acta Arith. (2024), arXiv:2208.03358.
--
--   This bundle declares:
--
--   - `Young.Hybrid.wShift`: The shifted weight $t \mapsto  w(|t - \tau |/T)$.
--   - `Young.Hybrid.famPair`: The $t$-integrand $½ (famG A + famG A')$.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/ErdosMath/blob/b193a61cf816dd758b6a55b000b3be0569e3005a/Young/Young/Hybrid/SInftyFam.lean

/-
Copyright 2026 Rasmus Rahbek Østergaard and contributors. Licensed under the Apache License 2.0.
-/
import Definitions.hex_20.hex_86.Def_EH_LargeSieve
import Definitions.hex_77.hex_1b.Def_Young_Hybrid_Averaging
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
import Definitions.hex_7b.hex_d0.Def_Young_Hybrid_SInftySep
import Definitions.hex_26.hex_94.Def_Young_Hybrid_Separation
import Definitions.hex_8b.hex_34.Def_Young_Hybrid_ShiftT
import Definitions.hex_f1.hex_dd.Def_Young_Hybrid_SmoothWeight
import Definitions.hex_cb.hex_ee.Def_Young_Hybrid_Statement
import Definitions.hex_2a.hex_85.Def_Young_Hybrid_Trivial
import Definitions.hex_0f.hex_74.Def_Young_Hybrid_WHatDecay
import Definitions.hex_42.hex_25.Def_Young_Hybrid_WeightBil
import Definitions.hex_f6.hex_ea.Def_Young_Hybrid_ZSeries
import Mathlib

/-!
# The separated family bound with the height shift (blueprint, Prop. 5.5 Step 8)

The separation (`SInftySep`) writes the joint weight `f(u, v)` as
`∫ c(z) (u₁/u₂)^{iτ} ψ_σ(u) \bar{(v₁/v₂)^{iτ} ψ'_σ(v)} F(z) dz` with `z = σ + iη`, `τ = cη`.
The factor `(u₁/u₂)^{iτ} \bar{(v₁/v₂)^{iτ}} = e^{iτL(u,v)}` moves the weight `w(|t|/T)` to
`w(|t − τ|/T)` (`wHat_mul_exp`); the unimodular `ψ_σ, ψ'_σ` go into the coefficients. For fixed
`σ`, the `η`-average of the shifted weight is controlled by `lintegral_shifted_le`, which gives the
gain `T/c` against one `Δ`-bound at height `2s`, `s ≥ max(4T, c)` (`norm_family_fsep_le`).
-/

open Finset MeasureTheory Filter
open scoped ComplexConjugate

namespace Young.Hybrid

/-- The shifted weight `t ↦ w(|t − τ|/T)`. -/
noncomputable def wShift (w : YWeight) (T τ t : ℝ) : ℝ := w.w (|t - τ| / T)











/-- The `t`-integrand `½ (famG A + famG A')`. -/
noncomputable def famPair (R : ℝ) (ℓ : ℕ) (N : ℝ) (A A' : ℕ × ℕ → ℂ) (t : ℝ) : ℝ :=
  (famG allΘ R ℓ N A t + famG allΘ R ℓ N A' t) / 2











end Young.Hybrid


