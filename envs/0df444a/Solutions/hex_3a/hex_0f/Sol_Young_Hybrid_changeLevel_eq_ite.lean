-- Prove2me | solution 1 for Young.Hybrid.changeLevel_eq_ite
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T17:05:14.769964+00:00
-- url     : https://prove2.me/submissions/9919e39f-7d79-4bfa-bbca-561cc426e902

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
import Theorems.hex_67.hex_15.Thm_Young_Hybrid_changeLevel_apply_coprime
import Theorems.hex_77.hex_c7.Thm_Young_Hybrid_char_natCast_eq_zero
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



theorem char_eq_zero_of_dvd (ξ : DirichletCharacter ℂ q) {p n : ℕ} (hp : ξ p = 0) (h : p ∣ n) :
    ξ n = 0 := by
  obtain ⟨k, rfl⟩ := h
  rw [Nat.cast_mul, map_mul, hp, zero_mul]



















end Young.Hybrid



open Complex Finset
open scoped ComplexConjugate
open Young
open Young.Hybrid
variable {q M L₀ : ℕ}

theorem solution [NeZero M] (hqM : q ∣ M) {ξ : DirichletCharacter ℂ q}
    (h : EulerSupp M L₀ ξ) (n : ℕ) :
    DirichletCharacter.changeLevel hqM ξ n = if Nat.Coprime n L₀ then ξ n else 0 := by
  by_cases hM : Nat.Coprime n M
  · have hL : Nat.Coprime n L₀ := by
      by_contra hc
      obtain ⟨p, hp, hpn, hpL⟩ := Nat.Prime.not_coprime_iff_dvd.1 hc
      have : p ∈ M.primeFactors := h.sub (Nat.mem_primeFactors.2 ⟨hp, hpL, h.ne⟩)
      exact Nat.Prime.not_coprime_iff_dvd.2 ⟨p, hp, hpn, Nat.dvd_of_mem_primeFactors this⟩ hM
    rw [if_pos hL, changeLevel_apply_coprime hqM ξ hM]
  · rw [char_natCast_eq_zero _ hM]
    split_ifs with hL
    · obtain ⟨p, hp, hpn, hpM⟩ := Nat.Prime.not_coprime_iff_dvd.1 hM
      have hpM' : p ∈ M.primeFactors := Nat.mem_primeFactors.2 ⟨hp, hpM, NeZero.ne M⟩
      have hpL : p ∉ L₀.primeFactors := fun hm ↦
        Nat.Prime.not_coprime_iff_dvd.2 ⟨p, hp, hpn, Nat.dvd_of_mem_primeFactors hm⟩ hL
      exact (char_eq_zero_of_dvd ξ (h.van p hpM' hpL) hpn).symm
    · rfl
