-- Prove2me | solution 1 for Young.Hybrid.mobCoef_eq_lamF
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T17:05:16.735595+00:00
-- url     : https://prove2.me/submissions/5f4de922-812c-44c5-ad6c-55d952766fe1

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
import Definitions.hex_15.hex_c1.Def_Young_Hybrid_SepPair
import Definitions.hex_ae.hex_c4.Def_Young_Hybrid_SepTools
import Definitions.hex_f1.hex_dd.Def_Young_Hybrid_SmoothWeight
import Definitions.hex_cb.hex_ee.Def_Young_Hybrid_Statement
import Definitions.hex_2a.hex_85.Def_Young_Hybrid_Trivial
import Definitions.hex_f6.hex_ea.Def_Young_Hybrid_ZSeries
import Theorems.hex_bd.hex_05.Thm_Young_Hybrid_pcoef_eq_lamF
import Theorems.hex_9e.hex_be.Thm_Young_Hybrid_primeProd_ne_zero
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





















/-! ### The Möbius coefficients -/

theorem prod_char_eq {M : ℕ} (ξ : DirichletCharacter ℂ M) (t : Finset ℕ) :
    ∏ p ∈ t, ξ p = ξ (primeProd t) := by
  unfold primeProd; rw [Nat.cast_prod, map_prod]

theorem prod_neg_char {M : ℕ} (ξ : DirichletCharacter ℂ M) (t : Finset ℕ) :
    ∏ p ∈ t, -ξ p = (-1) ^ t.card * ξ (primeProd t) := by
  rw [← prod_char_eq, ← prod_const, ← prod_mul_distrib]; simp





/-! ### The expansion of `H₀` -/











end Young.Hybrid



open Complex Finset
open scoped ComplexConjugate
open Young
open Young.Hybrid

/-- **The Möbius coefficient separates**: `mobCoef = (-1)^{|t₁| + |t₂|} \bar λ₁(g₁, g₂) λ₂(g₁, g₂)`. -/
theorem solution {M : ℕ} {ξ : DirichletCharacter ℂ M} {Φ₁ Φ₂ : ℕ → ℂ}
    (hξ : ∀ n : ℕ, ξ n = conj (Φ₁ n) * Φ₂ n) (t₁ t₂ : ℝ) {L : ℕ} {s₁ s₂ : Finset ℕ}
    (h₁ : s₁ ⊆ L.primeFactors) (h₂ : s₂ ⊆ L.primeFactors) :
    mobCoef ξ (t₂ - t₁) s₁ s₂ = (-1) ^ (s₁.card + s₂.card) *
      (conj (lamF Φ₁ t₁ (primeProd s₁, primeProd s₂)) * lamF Φ₂ t₂ (primeProd s₁, primeProd s₂)) := by
  rw [← pcoef_eq_lamF hξ t₁ t₂ (primeProd_ne_zero h₁) (primeProd_ne_zero h₂)]
  unfold mobCoef pcoef
  rw [prod_neg_char, prod_neg_char, pow_add]
  simp only
  ring
