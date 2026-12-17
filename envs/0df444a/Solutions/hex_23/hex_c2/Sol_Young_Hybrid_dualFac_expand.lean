-- Prove2me | solution 1 for Young.Hybrid.dualFac_expand
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T16:50:01.685325+00:00
-- url     : https://prove2.me/submissions/abae70ec-e6e8-453c-95a5-aa4c6d9d9dfe

/-
Copyright 2026 Rasmus Rahbek Østergaard and contributors. Licensed under the Apache License 2.0.
-/
import Definitions.hex_47.hex_ec.Def_Young_Hybrid_DualExpand
import Definitions.hex_26.hex_2b.Def_Young_Hybrid_DualMobius
import Definitions.hex_9f.hex_8c.Def_Young_Hybrid_DualShift
import Definitions.hex_d8.hex_6e.Def_Young_Hybrid_DualSum
import Definitions.hex_64.hex_88.Def_Young_Hybrid_ElemMellin
import Definitions.hex_31.hex_e1.Def_Young_Hybrid_FEPair
import Definitions.hex_94.hex_be.Def_Young_Hybrid_GammaDeriv
import Definitions.hex_eb.hex_58.Def_Young_Hybrid_GammaFactor
import Definitions.hex_62.hex_ba.Def_Young_Hybrid_GammaRatio
import Definitions.hex_9d.hex_4e.Def_Young_Hybrid_GaussWeight
import Definitions.hex_d9.hex_51.Def_Young_Hybrid_Gaussian
import Definitions.hex_e5.hex_2e.Def_Young_Hybrid_LFunGrowth
import Definitions.hex_f6.hex_ea.Def_Young_Hybrid_ZSeries
import Theorems.hex_ec.hex_51.Thm_Young_Hybrid_eulerFac_expand
import Theorems.hex_a8.hex_b5.Thm_Young_Hybrid_eulerFac_ne_zero
import Theorems.hex_4d.hex_3b.Thm_Young_Hybrid_natMul_cpow
import Theorems.hex_17.hex_8c.Thm_Young_Hybrid_primeProd_pos
import Mathlib

set_option maxHeartbeats 1600000

/-!
# Möbius expansion of the Euler factors in the dual (Theorem 1.5, stage E)

`E(w) = ∏_{p | M} (1 - χ*(p) p^{-w}) = Σ_{t ⊆ {p | M}} (∏_{p ∈ t} -χ*(p)) g_t^{-w}`, `g_t = ∏_{p ∈ t} p`.
Expanding the numerator `E(s - iu) E'(s + iu)` of `R(s, u)` writes the dual factor `D` as a finite
combination of the numerator-free factors `D₀` at the shifted lengths `N / (g₁ g₂)`
(`dualFac_expand`). This is Young's `g`-variable, which lets each piece be truncated at its own
dual length.
-/

open Complex MeasureTheory Finset

namespace Young.Hybrid































end Young.Hybrid



set_option maxHeartbeats 1600000
open Complex MeasureTheory Finset
open Young
open Young.Hybrid

/-- **The Möbius expansion of the dual factor.** -/
theorem solution {q M : ℕ} [NeZero M] (χs : DirichletCharacter ℂ q) (u : ℝ) {N : ℝ}
    (hN : 0 < N) {s : ℂ} (hs : s.re < 1) :
    dualFac q M χs u N s = ∑ t₁ ∈ M.primeFactors.powerset, ∑ t₂ ∈ M.primeFactors.powerset,
      mobCoef χs u t₁ t₂ * dualFac0 q M χs u (N / (primeProd t₁ * primeProd t₂ : ℕ)) s := by
  have hden : eulerFac M χs (1 - s - (u : ℂ) * I) * eulerFac M χs⁻¹ (1 - s + (u : ℂ) * I) ≠ 0 :=
    mul_ne_zero (eulerFac_ne_zero M χs (by simp; linarith))
      (eulerFac_ne_zero M χs⁻¹ (by simp; linarith))
  unfold dualFac Rfac
  rw [eulerFac_expand M χs (s - (u : ℂ) * I), eulerFac_expand M χs⁻¹ (s + (u : ℂ) * I),
    sum_mul_sum]
  simp only [dualFac0, div_eq_mul_inv]
  rw [mul_comm ((N : ℂ) ^ s), mul_assoc, mul_assoc, sum_mul, sum_mul]
  refine sum_congr rfl fun t₁ ht₁ ↦ ?_
  rw [sum_mul, sum_mul]
  refine sum_congr rfl fun t₂ ht₂ ↦ ?_
  have g1 := primeProd_pos (mem_powerset.1 ht₁)
  have g2 := primeProd_pos (mem_powerset.1 ht₂)
  have hg1 : ((primeProd t₁ : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 g1.ne'
  have hg2 : ((primeProd t₂ : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 g2.ne'
  have hNg : (((N / (primeProd t₁ * primeProd t₂ : ℕ) : ℝ)) : ℂ) ^ s *
      ((primeProd t₁ : ℕ) : ℂ) ^ s * ((primeProd t₂ : ℕ) : ℂ) ^ s = (N : ℂ) ^ s := by
    have hpos : (0 : ℝ) < (primeProd t₁ * primeProd t₂ : ℕ) := by
      exact_mod_cast Nat.mul_pos g1 g2
    rw [mul_assoc, ← natMul_cpow, ← ofReal_natCast,
      ← mul_cpow_ofReal_nonneg (by positivity) hpos.le, ← ofReal_mul, div_mul_cancel₀ _ hpos.ne']
  have c1 : ((primeProd t₁ : ℕ) : ℂ) ^ (-(s - (u : ℂ) * I)) =
      ((primeProd t₁ : ℕ) : ℂ) ^ ((u : ℂ) * I) * (((primeProd t₁ : ℕ) : ℂ) ^ s)⁻¹ := by
    rw [← cpow_neg, ← cpow_add _ _ hg1]; ring_nf
  have c2 : ((primeProd t₂ : ℕ) : ℂ) ^ (-(s + (u : ℂ) * I)) =
      ((primeProd t₂ : ℕ) : ℂ) ^ (-((u : ℂ) * I)) * (((primeProd t₂ : ℕ) : ℂ) ^ s)⁻¹ := by
    rw [← cpow_neg, ← cpow_add _ _ hg2]; ring_nf
  have hs1 : ((primeProd t₁ : ℕ) : ℂ) ^ s ≠ 0 := cpow_ne_zero_iff.2 (Or.inl hg1)
  have hs2 : ((primeProd t₂ : ℕ) : ℂ) ^ s ≠ 0 := cpow_ne_zero_iff.2 (Or.inl hg2)
  rw [c1, c2, ← hNg]
  unfold mobCoef
  simp only [div_eq_mul_inv]
  generalize ((primeProd t₁ : ℕ) : ℂ) ^ s = a at hs1 ⊢
  generalize ((primeProd t₂ : ℕ) : ℂ) ^ s = b at hs2 ⊢
  generalize (eulerFac M χs (1 - s - ↑u * I) * eulerFac M χs⁻¹ (1 - s + ↑u * I))⁻¹ = c
  generalize (((N * (((primeProd t₁ * primeProd t₂ : ℕ) : ℝ))⁻¹ : ℝ)) : ℂ) ^ s = d
  field_simp
