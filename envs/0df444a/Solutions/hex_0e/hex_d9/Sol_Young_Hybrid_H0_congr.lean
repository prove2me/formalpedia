-- Prove2me | solution 1 for Young.Hybrid.H0_congr
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T17:05:15.567456+00:00
-- url     : https://prove2.me/submissions/85e90034-7e7e-4ba6-86dc-7cc01bdafb90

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
import Definitions.hex_a6.hex_fc.Def_Young_Hybrid_SepE2
import Definitions.hex_df.hex_77.Def_Young_Hybrid_SepLine
import Definitions.hex_15.hex_c1.Def_Young_Hybrid_SepPair
import Definitions.hex_ae.hex_c4.Def_Young_Hybrid_SepTools
import Definitions.hex_f1.hex_dd.Def_Young_Hybrid_SmoothWeight
import Definitions.hex_cb.hex_ee.Def_Young_Hybrid_Statement
import Definitions.hex_2a.hex_85.Def_Young_Hybrid_Trivial
import Definitions.hex_f6.hex_ea.Def_Young_Hybrid_ZSeries
import Theorems.hex_d8.hex_95.Thm_Young_Hybrid_inv_apply_eq_conj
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







theorem eulerFac_congr {ξ : DirichletCharacter ℂ q} (h : EulerSupp M L₀ ξ) (w : ℂ) :
    eulerFac M ξ w = eulerFac L₀ ξ w := by
  unfold eulerFac
  symm
  refine prod_subset h.sub fun p hpM hpL ↦ ?_
  rw [h.van p hpM hpL, zero_mul, sub_zero]

theorem EulerSupp.inv {ξ : DirichletCharacter ℂ q} (h : EulerSupp M L₀ ξ) : EulerSupp M L₀ ξ⁻¹ :=
  ⟨h.ne, h.sub, fun p hpM hpL ↦ by rw [inv_apply_eq_conj, h.van p hpM hpL, map_zero]⟩













end Young.Hybrid



open Complex Finset
open scoped ComplexConjugate
open Young
open Young.Hybrid
variable {q M L₀ : ℕ}

theorem solution {ξ : DirichletCharacter ℂ q} (h : EulerSupp M L₀ ξ) (u : ℝ) (s : ℂ) :
    H0 M ξ u s = H0 L₀ ξ u s := by
  unfold H0; rw [eulerFac_congr h, eulerFac_congr h.inv]
