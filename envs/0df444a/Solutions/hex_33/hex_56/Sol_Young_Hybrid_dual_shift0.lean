-- Prove2me | solution 1 for Young.Hybrid.dual_shift0
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T17:30:18.940081+00:00
-- url     : https://prove2.me/submissions/bb846e85-2da7-418a-9d3e-33880b797dc0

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
import Theorems.hex_79.hex_0b.Thm_Young_Hybrid_differentiable_eulerFac
import Theorems.hex_f3.hex_91.Thm_Young_Hybrid_dualFac0_eq
import Theorems.hex_a6.hex_6b.Thm_Young_Hybrid_dual_shift_gen
import Theorems.hex_a8.hex_b5.Thm_Young_Hybrid_eulerFac_ne_zero
import Theorems.hex_c8.hex_8f.Thm_Young_Hybrid_norm_H0_le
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

























theorem differentiableOn_H0 {q : ℕ} (M : ℕ) (χs : DirichletCharacter ℂ q) (u : ℝ) :
    DifferentiableOn ℂ (H0 M χs u) lowerHP := by
  intro s hs
  have hs' : s.re < 1 := hs
  have d := differentiable_eulerFac M χs
  have d' := differentiable_eulerFac M χs⁻¹
  exact ((((d _).comp s ((differentiableAt_const _).sub differentiableAt_id |>.sub_const _)).mul
    ((d' _).comp s ((differentiableAt_const _).sub differentiableAt_id |>.add_const _))).inv
    (mul_ne_zero (eulerFac_ne_zero M χs (by simp; linarith))
      (eulerFac_ne_zero M χs⁻¹ (by simp; linarith)))).differentiableWithinAt





end Young.Hybrid



set_option maxHeartbeats 1600000
open Complex MeasureTheory Finset
open Young
open Young.Hybrid

/-- **Shifting the numerator-free dual weight past `s = 1/2`.** -/
theorem solution {q M : ℕ} [NeZero q] [NeZero M] (χs : DirichletCharacter ℂ q) (u : ℝ) {N : ℝ}
    (hN : 0 < N) {ε : ℝ} (hε : 0 < ε) (hε2 : ε < 1 / 2) {x : ℕ} (hx : 0 < x) :
    (∫ t : ℝ, gwM (((-ε : ℝ) : ℂ) + t * I) *
        (dualFac0 q M χs u N (((-ε : ℝ) : ℂ) + t * I) *
          (x : ℂ) ^ (-(1 - (((-ε : ℝ) : ℂ) + t * I))))) =
      2 * Real.pi * (gwM ((1 / 2 : ℝ) : ℂ) * (((N / x : ℝ)) : ℂ) ^ (((1 / 2 : ℝ) : ℂ)) *
          H0 M χs u (1 / 2) * (∏ p ∈ M.primeFactors, (1 - (p : ℂ)⁻¹)) / 2) +
        ∫ t : ℝ, gwM (((1 - ε : ℝ) : ℂ) + t * I) *
          (dualFac0 q M χs u N (((1 - ε : ℝ) : ℂ) + t * I) *
            (x : ℂ) ^ (-(1 - (((1 - ε : ℝ) : ℂ) + t * I)))) := by
  simp only [dualFac0_eq]
  exact dual_shift_gen (differentiableOn_H0 M χs u) hε hε2
    (fun s _ h2 ↦ norm_H0_le M χs u hε h2) u hN hx
