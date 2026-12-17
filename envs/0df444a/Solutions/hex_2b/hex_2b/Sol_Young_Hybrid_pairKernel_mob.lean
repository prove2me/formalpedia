-- Prove2me | solution 1 for Young.Hybrid.pairKernel_mob
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T17:33:00.611477+00:00
-- url     : https://prove2.me/submissions/6f4281ec-a19d-4ee7-a992-a29a04a917cc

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
import Definitions.hex_3a.hex_80.Def_Young_Hybrid_PairSplit
import Definitions.hex_f6.hex_ea.Def_Young_Hybrid_ZSeries
import Theorems.hex_23.hex_c2.Thm_Young_Hybrid_dualFac_expand
import Theorems.hex_a1.hex_06.Thm_Young_Hybrid_dual_expand
import Theorems.hex_b4.hex_81.Thm_Young_Hybrid_integrable_dual0_term
import Theorems.hex_17.hex_8c.Thm_Young_Hybrid_primeProd_pos
import Theorems.hex_13.hex_2c.Thm_Young_Hybrid_summable_pairCoef_dualW
import Theorems.hex_08.hex_3e.Thm_Young_Hybrid_xc_pos
import Mathlib

/-!
# The split of an off-diagonal pair kernel (Theorem 1.5, stage E)

Combining the dual expansion, the Möbius expansion of the Euler factors and the shift past
`s = 1/2`, an off-diagonal pair kernel is the elementary polar term plus three error pieces
(`pairKernel_split`).
-/

open Complex MeasureTheory Finset

namespace Young.Hybrid







/-! ### The dual weights -/













/-! ### Splitting a `tsum` along a finite set -/





theorem gN_pos {N : ℝ} (hN : 0 < N) {M : ℕ} {t₁ t₂ : Finset ℕ} (h₁ : t₁ ⊆ M.primeFactors)
    (h₂ : t₂ ⊆ M.primeFactors) : 0 < gN N t₁ t₂ := by
  unfold gN
  have := primeProd_pos h₁; have := primeProd_pos h₂
  positivity





/-! ### Truncation -/













end Young.Hybrid



open Complex MeasureTheory Finset
open Young
open Young.Hybrid

/-- **The off-diagonal pair kernel as a sum over the Möbius pieces.** -/
theorem solution {q M : ℕ} [NeZero q] [NeZero M] (hqM : q ∣ M) {χs : DirichletCharacter ℂ q}
    (hp : χs.IsPrimitive) (he : χs.Even) (h1 : χs ≠ 1) (u : ℝ) {N : ℝ} (hN : 0 < N) {ε : ℝ}
    (hε : 0 < ε) (hε2 : ε ≤ 1 / 2) :
    pairKernel (DirichletCharacter.changeLevel hqM χs) u N =
      ∑ t₁ ∈ M.primeFactors.powerset, ∑ t₂ ∈ M.primeFactors.powerset, mobCoef χs u t₁ t₂ *
        ∑' c : CopPair, pairCoef (DirichletCharacter.changeLevel hqM χs) u c.1 *
          dualW q M χs u (gN N t₁ t₂) (-ε) (xc c) := by
  set χ := DirichletCharacter.changeLevel hqM χs
  rw [dual_expand hqM hp he h1 u hN hε hε2]
  have hV : ∀ c : CopPair, (1 / (2 * Real.pi) * ∫ t : ℝ, gwM (((-ε : ℝ) : ℂ) + t * I) *
      (dualFac q M χs u N (((-ε : ℝ) : ℂ) + t * I) *
        (((c.1.1 + 1) * (c.1.2 + 1) : ℕ) : ℂ) ^ (-(1 - (((-ε : ℝ) : ℂ) + t * I))))) =
      ∑ t₁ ∈ M.primeFactors.powerset, ∑ t₂ ∈ M.primeFactors.powerset,
        mobCoef χs u t₁ t₂ * dualW q M χs u (gN N t₁ t₂) (-ε) (xc c) := by
    intro c
    have hpt : ∀ t : ℝ, gwM (((-ε : ℝ) : ℂ) + t * I) *
        (dualFac q M χs u N (((-ε : ℝ) : ℂ) + t * I) *
          (((c.1.1 + 1) * (c.1.2 + 1) : ℕ) : ℂ) ^ (-(1 - (((-ε : ℝ) : ℂ) + t * I)))) =
        ∑ t₁ ∈ M.primeFactors.powerset, ∑ t₂ ∈ M.primeFactors.powerset,
          mobCoef χs u t₁ t₂ * (gwM (((-ε : ℝ) : ℂ) + t * I) *
            (dualFac0 q M χs u (gN N t₁ t₂) (((-ε : ℝ) : ℂ) + t * I) *
              ((xc c : ℕ) : ℂ) ^ (-(1 - (((-ε : ℝ) : ℂ) + t * I))))) := by
      intro t
      rw [dualFac_expand χs u hN (by simp; linarith), sum_mul, mul_sum]
      refine sum_congr rfl fun t₁ _ ↦ ?_
      rw [sum_mul, mul_sum]
      refine sum_congr rfl fun t₂ _ ↦ ?_
      unfold gN xc
      ring
    simp only [hpt]
    have hint : ∀ t₁ ∈ M.primeFactors.powerset, ∀ t₂ ∈ M.primeFactors.powerset,
        Integrable fun t : ℝ ↦ mobCoef χs u t₁ t₂ * (gwM (((-ε : ℝ) : ℂ) + t * I) *
          (dualFac0 q M χs u (gN N t₁ t₂) (((-ε : ℝ) : ℂ) + t * I) *
            ((xc c : ℕ) : ℂ) ^ (-(1 - (((-ε : ℝ) : ℂ) + t * I))))) := fun t₁ h₁ t₂ h₂ ↦
      (integrable_dual0_term χs u (gN_pos hN (mem_powerset.1 h₁) (mem_powerset.1 h₂)) hε hε2
        (xc_pos c)).const_mul _
    rw [integral_finsetSum _ fun t₁ h₁ ↦ integrable_finsetSum _ fun t₂ h₂ ↦ hint t₁ h₁ t₂ h₂,
      mul_sum]
    refine sum_congr rfl fun t₁ h₁ ↦ ?_
    rw [integral_finsetSum _ fun t₂ h₂ ↦ hint t₁ h₁ t₂ h₂, mul_sum]
    refine sum_congr rfl fun t₂ _ ↦ ?_
    rw [integral_const_mul]
    unfold dualW
    push_cast
    ring
  simp only [hV, mul_sum]
  rw [Summable.tsum_finsetSum fun t₁ _ ↦ summable_sum fun t₂ _ ↦
    summable_pairCoef_dualW χs u (gN_pos hN (mem_powerset.1 ‹_›) (mem_powerset.1 ‹_›)) hε hε2 _]
  refine sum_congr rfl fun t₁ h₁ ↦ ?_
  rw [Summable.tsum_finsetSum fun t₂ h₂ ↦
    summable_pairCoef_dualW χs u (gN_pos hN (mem_powerset.1 h₁) (mem_powerset.1 h₂)) hε hε2 _]
  refine sum_congr rfl fun t₂ _ ↦ ?_
  rw [← tsum_mul_left]
  exact tsum_congr fun c ↦ by ring
