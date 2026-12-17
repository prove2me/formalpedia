-- Prove2me | solution 1 for Young.Hybrid.e2_integrand_sep
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T17:10:13.974803+00:00
-- url     : https://prove2.me/submissions/a381b4b3-8807-45d3-8ba0-fa1b4c1b17de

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
import Theorems.hex_0e.hex_d9.Thm_Young_Hybrid_H0_congr
import Theorems.hex_3a.hex_0f.Thm_Young_Hybrid_changeLevel_eq_ite
import Theorems.hex_f0.hex_cd.Thm_Young_Hybrid_factored_ne_zero
import Theorems.hex_d8.hex_79.Thm_Young_Hybrid_hasSum_H0
import Theorems.hex_d8.hex_95.Thm_Young_Hybrid_inv_apply_eq_conj
import Theorems.hex_26.hex_ed.Thm_Young_Hybrid_mobCoef_eq_lamF
import Theorems.hex_a9.hex_cd.Thm_Young_Hybrid_pairCoef_eq_pcoef
import Theorems.hex_bd.hex_05.Thm_Young_Hybrid_pcoef_eq_lamF
import Theorems.hex_c4.hex_e6.Thm_Young_Hybrid_xc_coprime_iff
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























end Young.Hybrid



open Complex Finset
open scoped ComplexConjugate
open Young
open Young.Hybrid
variable {q M L₀ : ℕ}

/-- **The separated integrand.** -/
theorem solution [NeZero q] [NeZero M] (hqM : q ∣ M) {ξ : DirichletCharacter ℂ q}
    {Φ₁ Φ₂ : ℕ → ℂ} (hξ : ∀ n : ℕ, ξ n = conj (Φ₁ n) * Φ₂ n) (h : EulerSupp M L₀ ξ)
    {s₁ s₂ : Finset ℕ} (h₁ : s₁ ⊆ L₀.primeFactors) (h₂ : s₂ ⊆ L₀.primeFactors) (N' : ℝ) {s : ℂ}
    (hs : s.re < 1) (C : Finset CopPair) (t₁ t₂ : ℝ) :
    dualFac0 q M ξ (t₂ - t₁) N' s * mobCoef ξ (t₂ - t₁) s₁ s₂ *
        ∑ c ∈ C, pairCoef (DirichletCharacter.changeLevel hqM ξ) (t₂ - t₁) c.1 *
          ((xc c : ℕ) : ℂ) ^ (-(1 - s)) =
      (N' : ℂ) ^ s * (q : ℂ) ^ (1 - 2 * s) * DirichletCharacter.LFunctionTrivChar M (2 * (1 - s)) *
        (-1) ^ (s₁.card + s₂.card) * gammaFac (1 - s) (t₂ - t₁) *
        (∑' d, eD s d * (conj (rhoD Φ₁ (primeProd s₁) (primeProd s₂) (L := L₀) d t₁) *
          rhoD Φ₂ (primeProd s₁) (primeProd s₂) d t₂)) *
        ∑ c ∈ C.filter (fun c ↦ Nat.Coprime (xc c) L₀),
          ((xc c : ℕ) : ℂ) ^ (-(1 - s)) * (conj (lamC Φ₁ t₁ c) * lamC Φ₂ t₂ c) := by
  set g₁ := primeProd s₁
  set g₂ := primeProd s₂
  have hd0 : dualFac0 q M ξ (t₂ - t₁) N' s = (N' : ℂ) ^ s * ((q : ℂ) ^ (1 - 2 * s) *
      gammaFac (1 - s) (t₂ - t₁)) * DirichletCharacter.LFunctionTrivChar M (2 * (1 - s)) *
        H0 L₀ ξ (t₂ - t₁) s := by
    rw [← H0_congr h]; unfold dualFac0 H0; rw [div_eq_mul_inv]
  have hT : ∑' d, eD s d * (conj (rhoD Φ₁ g₁ g₂ (L := L₀) d t₁) * rhoD Φ₂ g₁ g₂ d t₂) =
      (conj (lamF Φ₁ t₁ (g₁, g₂)) * lamF Φ₂ t₂ (g₁, g₂)) * H0 L₀ ξ (t₂ - t₁) s := by
    rw [← (hasSum_H0 ξ L₀ (t₂ - t₁) hs).tsum_eq, ← tsum_mul_left]
    refine tsum_congr fun d ↦ ?_
    unfold h0Term rhoD eD
    rw [pcoef_eq_lamF hξ t₁ t₂ (factored_ne_zero d.1) (factored_ne_zero d.2), map_mul]
    ring
  have hM := mobCoef_eq_lamF hξ t₁ t₂ h₁ h₂
  have hC : ∑ c ∈ C, pairCoef (DirichletCharacter.changeLevel hqM ξ) (t₂ - t₁) c.1 *
        ((xc c : ℕ) : ℂ) ^ (-(1 - s)) =
      ∑ c ∈ C.filter (fun c ↦ Nat.Coprime (xc c) L₀),
        ((xc c : ℕ) : ℂ) ^ (-(1 - s)) * (conj (lamC Φ₁ t₁ c) * lamC Φ₂ t₂ c) := by
    rw [sum_filter]
    refine sum_congr rfl fun c _ ↦ ?_
    rw [pairCoef_eq_pcoef]
    unfold pcoef
    simp only
    rw [inv_apply_eq_conj, changeLevel_eq_ite hqM h, changeLevel_eq_ite hqM h]
    by_cases hc : Nat.Coprime (xc c) L₀
    · rw [if_pos hc]
      obtain ⟨ha, hb⟩ := (xc_coprime_iff c L₀).1 hc
      rw [if_pos ha, if_pos hb]
      have := pcoef_eq_lamF hξ t₁ t₂ (m := c.1.1 + 1) (n := c.1.2 + 1) (by omega) (by omega)
      unfold pcoef at this
      simp only at this
      rw [inv_apply_eq_conj] at this
      unfold lamC
      push_cast at this ⊢
      rw [← this]
      ring
    · rw [if_neg hc]
      rcases not_and_or.1 (fun h' ↦ hc ((xc_coprime_iff c L₀).2 h')) with ha | hb
      · rw [if_neg ha]; ring
      · rw [if_neg hb]; simp
  rw [hd0, hM, hC, hT]
  ring
