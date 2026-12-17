-- Prove2me | Definitions.hex_15.hex_c1.Def_Young_Hybrid_SepPair
-- name    : Young_Hybrid_SepPair
-- status  : Definition
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T16:55:21.714483+00:00
-- url     : https://prove2.me/theorems/15c19042-142a-58e2-960a-12716c96c808
-- title:
--   Young hybrid large sieve: SepPair definitions
-- statement:
--   Definitions for module `SepPair` of the Lean formalisation of M. P. Young, *The large sieve for self-dual Eisenstein series of varying levels*, Acta Arith. (2024), arXiv:2208.03358.
--
--   This bundle declares:
--
--   - `Young.Hybrid.lamF`: $\lambda _\Phi (t)(m, n) = \Phi (m) \bar \Phi (n) (m/n)^{it}$.
--   - `Young.Hybrid.pcoef`: The pair coefficient $\xi (m) (m)^{iu} \bar \xi (n) n^{-iu}$ on raw pairs.
--   - `Young.Hybrid.h0Term`: The $d$-term of $H_0(s)$: $\xi (d_1) \bar \xi (d_2) (d_1/d_2)^{iu} (d_1 d_2)^{-(1-s)}$.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/ErdosMath/blob/b193a61cf816dd758b6a55b000b3be0569e3005a/Young/Young/Hybrid/SepPair.lean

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
import Definitions.hex_ae.hex_c4.Def_Young_Hybrid_SepTools
import Definitions.hex_f1.hex_dd.Def_Young_Hybrid_SmoothWeight
import Definitions.hex_cb.hex_ee.Def_Young_Hybrid_Statement
import Definitions.hex_2a.hex_85.Def_Young_Hybrid_Trivial
import Definitions.hex_f6.hex_ea.Def_Young_Hybrid_ZSeries
import Mathlib

/-!
# Separating the pair coefficients (Theorem 1.5, stage E2)

When the pair character factors as `ξ(n) = \bar Φ₁(n) Φ₂(n)`, every coefficient of the pair kernel
separates: `ξ(m) \bar ξ(n) (m/n)^{i(t₂ - t₁)} = \bar λ_{Φ₁}(t₁)(m, n) · λ_{Φ₂}(t₂)(m, n)`
(`pcoef_eq_lamF`). This applies to the coefficients `pairCoef`, the Möbius coefficients `mobCoef`
(`mobCoef_eq_lamF`) and the expansion of the reciprocal Euler factors `H₀` (`hasSum_H0`).
-/

open Complex Finset
open scoped ComplexConjugate

namespace Young.Hybrid

/-- `λ_Φ(t)(m, n) = Φ(m) \bar Φ(n) (m/n)^{it}`. -/
noncomputable def lamF (Φ : ℕ → ℂ) (t : ℝ) (p : ℕ × ℕ) : ℂ :=
  Φ p.1 * conj (Φ p.2) * Complex.exp ((t * (Real.log p.1 - Real.log p.2) : ℝ) * Complex.I)









/-- The pair coefficient `ξ(m) (m)^{iu} \bar ξ(n) n^{-iu}` on raw pairs. -/
noncomputable def pcoef {M : ℕ} (χ : DirichletCharacter ℂ M) (u : ℝ) (p : ℕ × ℕ) : ℂ :=
  χ p.1 * (p.1 : ℂ) ^ ((u : ℂ) * I) * (χ⁻¹ p.2 * (p.2 : ℂ) ^ (-((u : ℂ) * I)))









/-! ### The Möbius coefficients -/









/-! ### The expansion of `H₀` -/

/-- The `d`-term of `H₀(s)`: `ξ(d₁) \bar ξ(d₂) (d₁/d₂)^{iu} (d₁ d₂)^{-(1-s)}`. -/
noncomputable def h0Term {M L : ℕ} (ξ : DirichletCharacter ℂ M) (u : ℝ) (s : ℂ)
    (d : Nat.factoredNumbers L.primeFactors × Nat.factoredNumbers L.primeFactors) : ℂ :=
  pcoef ξ u ((d.1 : ℕ), (d.2 : ℕ)) * ((((d.1 : ℕ) : ℂ)) ^ (-(1 - s)) * (((d.2 : ℕ) : ℂ)) ^ (-(1 - s)))









end Young.Hybrid


