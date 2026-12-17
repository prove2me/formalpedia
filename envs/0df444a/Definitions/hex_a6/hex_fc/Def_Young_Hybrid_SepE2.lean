-- Prove2me | Definitions.hex_a6.hex_fc.Def_Young_Hybrid_SepE2
-- name    : Young_Hybrid_SepE2
-- status  : Definition
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T16:59:02.48548+00:00
-- url     : https://prove2.me/theorems/a6fc484c-537c-56ab-953c-3d3a52c349b3
-- title:
--   Young hybrid large sieve: SepE2 definitions
-- statement:
--   Definitions for module `SepE2` of the Lean formalisation of M. P. Young, *The large sieve for self-dual Eisenstein series of varying levels*, Acta Arith. (2024), arXiv:2208.03358.
--
--   This bundle declares:
--
--   - `Young.Hybrid.rhoD`: The side factor of the $d$-sum: $\lambda _\Phi (t)(g_1, g_2) \lambda _\Phi (t)(d_1, d_2)$.
--   - `Young.Hybrid.lamC`: The side factor of the $c$-sum: $\lambda _\Phi (t)(m, n)$ for $c = (m - 1, n - 1)$.
--   - `Young.Hybrid.eD`: The $d$-weight $(d_1 d_2)^{-(1-s)}$.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/ErdosMath/blob/b193a61cf816dd758b6a55b000b3be0569e3005a/Young/Young/Hybrid/SepE2.lean

/-
Copyright 2026 Rasmus Rahbek Østergaard and contributors. Licensed under the Apache License 2.0.
-/
import Definitions.hex_20.hex_86.Def_EH_LargeSieve
import Definitions.hex_d3.hex_d8.Def_Young_Hybrid_Bootstrap
import Definitions.hex_11.hex_ba.Def_Young_Hybrid_CharPairs
import Definitions.hex_f6.hex_9b.Def_Young_Hybrid_Characters
import Definitions.hex_24.hex_2e.Def_Young_Hybrid_Delta2
import Definitions.hex_bb.hex_fa.Def_Young_Hybrid_Discrete
import Definitions.hex_47.hex_ec.Def_Young_Hybrid_DualExpand
import Definitions.hex_26.hex_2b.Def_Young_Hybrid_DualMobius
import Definitions.hex_9f.hex_8c.Def_Young_Hybrid_DualShift
import Definitions.hex_d8.hex_6e.Def_Young_Hybrid_DualSum
import Definitions.hex_36.hex_b3.Def_Young_Hybrid_Duality
import Definitions.hex_64.hex_88.Def_Young_Hybrid_ElemMellin
import Definitions.hex_31.hex_e1.Def_Young_Hybrid_FEPair
import Definitions.hex_94.hex_be.Def_Young_Hybrid_GammaDeriv
import Definitions.hex_eb.hex_58.Def_Young_Hybrid_GammaFactor
import Definitions.hex_62.hex_ba.Def_Young_Hybrid_GammaRatio
import Definitions.hex_9d.hex_4e.Def_Young_Hybrid_GaussWeight
import Definitions.hex_d9.hex_51.Def_Young_Hybrid_Gaussian
import Definitions.hex_2b.hex_d0.Def_Young_Hybrid_HybridSieve
import Definitions.hex_e5.hex_2e.Def_Young_Hybrid_LFunGrowth
import Definitions.hex_ca.hex_40.Def_Young_Hybrid_Lemma54
import Definitions.hex_12.hex_13.Def_Young_Hybrid_MonoN
import Definitions.hex_a5.hex_02.Def_Young_Hybrid_MonoQ
import Definitions.hex_e3.hex_27.Def_Young_Hybrid_Norm
import Definitions.hex_1d.hex_4b.Def_Young_Hybrid_PairDecomp
import Definitions.hex_3a.hex_80.Def_Young_Hybrid_PairSplit
import Definitions.hex_40.hex_81.Def_Young_Hybrid_PrimDetect
import Definitions.hex_0f.hex_e8.Def_Young_Hybrid_PrimeBlock
import Definitions.hex_e4.hex_f5.Def_Young_Hybrid_QSplit
import Definitions.hex_0d.hex_34.Def_Young_Hybrid_Reduction
import Definitions.hex_df.hex_77.Def_Young_Hybrid_SepLine
import Definitions.hex_15.hex_c1.Def_Young_Hybrid_SepPair
import Definitions.hex_ae.hex_c4.Def_Young_Hybrid_SepTools
import Definitions.hex_f1.hex_dd.Def_Young_Hybrid_SmoothWeight
import Definitions.hex_cb.hex_ee.Def_Young_Hybrid_Statement
import Definitions.hex_2a.hex_85.Def_Young_Hybrid_Trivial
import Definitions.hex_f6.hex_ea.Def_Young_Hybrid_ZSeries
import Mathlib

/-!
# The separated integrand of the shifted-line term (Theorem 1.5, stage E2)

For a pair character `ξ(n) = \bar Φ₁(n) Φ₂(n)` mod `q`, induced to level `M`, whose Euler factors
live on the primes of a config-level modulus `L₀` (`ξ(p) = 0` for the other primes of `M`), the
integrand of the shifted-line term at `s` and `u = t₂ - t₁` is
`N'^s q^{1-2s} L(2-2s, χ₀) (-1)^{|s₁|+|s₂|} γ_{1-s}(u) · Σ'_d e_d \bar ρ₁ ρ₂ · Σ_c f_c \bar Λ₁ Λ₂`
(`e2_integrand_sep`), the shape bounded by `bilBound_sep`.
-/

open Complex Finset
open scoped ComplexConjugate

namespace Young.Hybrid

variable {q M L₀ : ℕ}

/-- `L₀` carries the Euler factors of `ξ` at level `M`. -/
structure EulerSupp (M L₀ : ℕ) (ξ : DirichletCharacter ℂ q) : Prop where
  ne : L₀ ≠ 0
  sub : L₀.primeFactors ⊆ M.primeFactors
  van : ∀ p ∈ M.primeFactors, p ∉ L₀.primeFactors → ξ p = 0











/-- The side factor of the `d`-sum: `λ_Φ(t)(g₁, g₂) λ_Φ(t)(d₁, d₂)`. -/
noncomputable def rhoD (Φ : ℕ → ℂ) (g₁ g₂ : ℕ) {L : ℕ}
    (d : Nat.factoredNumbers L.primeFactors × Nat.factoredNumbers L.primeFactors) (t : ℝ) : ℂ :=
  lamF Φ t (g₁, g₂) * lamF Φ t ((d.1 : ℕ), (d.2 : ℕ))

/-- The side factor of the `c`-sum: `λ_Φ(t)(m, n)` for `c = (m - 1, n - 1)`. -/
noncomputable def lamC (Φ : ℕ → ℂ) (t : ℝ) (c : CopPair) : ℂ :=
  lamF Φ t (c.1.1 + 1, c.1.2 + 1)

/-- The `d`-weight `(d₁ d₂)^{-(1-s)}`. -/
noncomputable def eD (s : ℂ) {L : ℕ}
    (d : Nat.factoredNumbers L.primeFactors × Nat.factoredNumbers L.primeFactors) : ℂ :=
  (((d.1 : ℕ) : ℂ)) ^ (-(1 - s)) * (((d.2 : ℕ) : ℂ)) ^ (-(1 - s))





end Young.Hybrid


