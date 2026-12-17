-- Prove2me | Definitions.hex_a3.hex_97.Def_Young_Hybrid_MainKey
-- name    : Young_Hybrid_MainKey
-- status  : Definition
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T16:43:34.569887+00:00
-- url     : https://prove2.me/theorems/a39757f3-b683-534b-9b95-6b89f91616ed
-- title:
--   Young hybrid large sieve: MainKey definitions
-- statement:
--   Definitions for module `MainKey` of the Lean formalisation of M. P. Young, *The large sieve for self-dual Eisenstein series of varying levels*, Acta Arith. (2024), arXiv:2208.03358.
--
--   This bundle declares:
--
--   - `Young.Hybrid.wGen`: The common shape of all the per-pair weights of the main term, in reduced coordinates: $\sum _{d \mid  g} \mu (d) \sum _{r_0 \mid  (kg)^\infty } \sum _\chi  [(c, K) = 1] 1[dkr_0 \mid  m_1 - m_2] \chi (m_1)\bar \chi (m_2) \kappa _0(c, K) h(d, r_0, c)$.
--   - `Young.Hybrid.hJ`: The dyadic $V$-weight of $S^{(0)}_\infty $ at conductor size $n = r_0 c$: $\sum _j ω_0(2D/2^j) [n \le  4\cdot 2^j/(kQ)]$.
--   - `Young.Hybrid.hOm`: The small-$V$ weight $\sum _{j \le  J_0+1} ω_0(2D/2^j) [4\cdot 2^j/(kQ) < n \le  Y_c]$ (the part $S^{(0)}_{\infty ,2}$).
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/ErdosMath/blob/b193a61cf816dd758b6a55b000b3be0569e3005a/Young/Young/Hybrid/MainKey.lean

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
import Definitions.hex_31.hex_d4.Def_Young_Hybrid_MainPair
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
import Definitions.hex_b2.hex_96.Def_Young_Hybrid_SInftyMainShift
import Definitions.hex_04.hex_fe.Def_Young_Hybrid_SInftyPrim
import Definitions.hex_26.hex_94.Def_Young_Hybrid_Separation
import Definitions.hex_c9.hex_de.Def_Young_Hybrid_SmoothCount
import Definitions.hex_f1.hex_dd.Def_Young_Hybrid_SmoothWeight
import Definitions.hex_cb.hex_ee.Def_Young_Hybrid_Statement
import Definitions.hex_2a.hex_85.Def_Young_Hybrid_Trivial
import Definitions.hex_0f.hex_74.Def_Young_Hybrid_WHatDecay
import Definitions.hex_f6.hex_ea.Def_Young_Hybrid_ZSeries
import Mathlib

/-!
# The key Möbius identity for the main term (blueprint, Section 5.5)

For coprime `g, k` and `D ≠ 0`,
`∑_{d ∣ g} μ(d) ∑_{r₀ ∣ (kg)^∞} [d k r₀ ∣ D] F(d r₀) = ∑_{r ∣ k^∞} [k r ∣ D] F(r)`.
Grouping by `n = d r₀`, the weight of `n` is `∑_{d ∣ (g, n)} μ(d) = [(g, n) = 1]`.
-/

open Finset Complex ArithmeticFunction
open scoped ComplexConjugate ArithmeticFunction.Moebius

namespace Young.Hybrid









open scoped Classical in
/-- The common shape of all the per-pair weights of the main term, in reduced coordinates:
`∑_{d ∣ g} μ(d) ∑_{r₀ ∣ (kg)^∞} ∑_χ [(c, K) = 1] 1[dkr₀ ∣ m₁ − m₂] χ(m₁)\bar χ(m₂) κ₀(c, K) h(d, r₀, c)`. -/
noncomputable def wGen (B k g m₁ m₂ : ℕ) (h : ℕ → ℕ → ℕ → ℂ) : ℂ :=
  ∑ d ∈ g.divisors, (μ d : ℂ) * ∑ r₀ ∈ Icc 1 B, ∑ x ∈ allPrim B,
    if (∀ p, p.Prime → p ∣ r₀ → p ∣ k * g) ∧ Nat.Coprime x.1 (k * g * (m₁ * m₂)) then
      indC m₁ m₂ (d * k * r₀) * (x.2 m₁ * conj (x.2 m₂)) * kap0 x.1 (k * g * (m₁ * m₂)) *
        h d r₀ x.1
    else 0



/-- The dyadic `V`-weight of `S^{(0)}_∞` at conductor size `n = r₀ c`:
`∑_j ω₀(2D/2^j) [n ≤ 4·2^j/(kQ)]`. -/
noncomputable def hJ (Q : ℝ) (k J D n : ℕ) : ℂ :=
  ∑ j ∈ range (J + 2), if ((n : ℕ) : ℝ) ≤ 4 * 2 ^ j / (k * Q) then
    (omega0 (2 * (D : ℝ) / 2 ^ j) : ℂ) else 0





















/-- The small-`V` weight `∑_{j ≤ J₀+1} ω₀(2D/2^j) [4·2^j/(kQ) < n ≤ Y_c]`
(the part `S^{(0)}_{∞,2}`). -/
noncomputable def hOm (Q : ℝ) (k J₀ D : ℕ) (Yc : ℝ) (n : ℕ) : ℂ :=
  ∑ j ∈ range (J₀ + 2), if 4 * 2 ^ j / (k * Q) < ((n : ℕ) : ℝ) ∧
      ((n : ℕ) : ℝ) ≤ Yc then (omega0 (2 * (D : ℝ) / 2 ^ j) : ℂ) else 0





end Young.Hybrid


