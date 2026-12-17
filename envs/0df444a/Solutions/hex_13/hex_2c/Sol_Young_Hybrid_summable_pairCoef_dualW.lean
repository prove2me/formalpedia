-- Prove2me | solution 1 for Young.Hybrid.summable_pairCoef_dualW
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T17:30:21.470417+00:00
-- url     : https://prove2.me/submissions/ffce4fe1-8471-4e66-ba35-d9b0355a7ddf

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
import Theorems.hex_b4.hex_81.Thm_Young_Hybrid_integrable_dual0_term
import Theorems.hex_0f.hex_4a.Thm_Young_Hybrid_summable_norm_pairCoef_cop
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











theorem norm_dualW_le {q M : ℕ} [NeZero q] [NeZero M] (χs : DirichletCharacter ℂ q) (u : ℝ)
    {N : ℝ} (hN : 0 < N) {ε : ℝ} (hε : 0 < ε) (hε2 : ε ≤ 1 / 2) :
    ∃ J : ℝ, 0 ≤ J ∧ ∀ x : ℕ, 0 < x →
      ‖dualW q M χs u N (-ε) x‖ ≤ J * (x : ℝ) ^ (-(1 + ε)) := by
  have hi := (integrable_dual0_term χs u hN hε hε2 (M := M) (x := 1) one_pos).norm
  set J₀ := ∫ t : ℝ, ‖gwM (((-ε : ℝ) : ℂ) + t * I) *
      (dualFac0 q M χs u N (((-ε : ℝ) : ℂ) + t * I) *
        ((1 : ℕ) : ℂ) ^ (-(1 - (((-ε : ℝ) : ℂ) + t * I))))‖
  refine ⟨1 / (2 * Real.pi) * J₀, by
    have : 0 ≤ J₀ := integral_nonneg fun _ ↦ norm_nonneg _
    positivity, fun x hx ↦ ?_⟩
  unfold dualW
  rw [norm_mul, mul_assoc]
  have hπ : ‖(1 / (2 * Real.pi) : ℂ)‖ = 1 / (2 * Real.pi) := by
    rw [norm_div, norm_one, norm_mul, Complex.norm_two, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos Real.pi_pos]
  rw [hπ]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [← integral_mul_const]
  refine norm_integral_le_of_norm_le (hi.mul_const _) (Filter.Eventually.of_forall fun t ↦ ?_)
  apply le_of_eq
  rw [norm_mul, norm_mul, norm_mul, norm_mul, Nat.cast_one, one_cpow, norm_one, mul_one,
    norm_natCast_cpow_of_pos hx]
  have hre : (-(1 - (((-ε : ℝ) : ℂ) + t * I))).re = -(1 + ε) := by simp; ring
  rw [hre]
  ring

/-! ### Splitting a `tsum` along a finite set -/











/-! ### Truncation -/













end Young.Hybrid



open Complex MeasureTheory Finset
open Young
open Young.Hybrid

theorem solution {q M : ℕ} [NeZero q] [NeZero M] (χs : DirichletCharacter ℂ q)
    {χ : DirichletCharacter ℂ M} (u : ℝ) {N : ℝ} (hN : 0 < N) {ε : ℝ} (hε : 0 < ε)
    (hε2 : ε ≤ 1 / 2) (a : ℂ) :
    Summable fun c : CopPair ↦ pairCoef χ u c.1 * (a * dualW q M χs u N (-ε) (xc c)) := by
  obtain ⟨J, hJ, hb⟩ := norm_dualW_le χs u hN hε hε2 (M := M)
  have hs := summable_norm_pairCoef_cop χ u (w := ((1 + ε : ℝ) : ℂ)) (by simp; linarith)
  refine Summable.of_norm_bounded (g := fun c : CopPair ↦ ‖a‖ * J *
    ‖pairCoef χ u c.1 * (((c.1.1 + 1) * (c.1.2 + 1) : ℕ) : ℂ) ^ (-((1 + ε : ℝ) : ℂ))‖)
    (hs.mul_left _) fun c ↦ ?_
  rw [norm_mul, norm_mul, norm_mul, norm_natCast_cpow_of_pos (by positivity)]
  have h := hb (xc c) (xc_pos c)
  have e : (-((1 + ε : ℝ) : ℂ)).re = -(1 + ε) := by simp
  rw [e]
  unfold xc at h
  calc ‖pairCoef χ u c.1‖ * (‖a‖ * ‖dualW q M χs u N (-ε) (xc c)‖)
      ≤ ‖pairCoef χ u c.1‖ * (‖a‖ * (J * (((c.1.1 + 1) * (c.1.2 + 1) : ℕ) : ℝ) ^ (-(1 + ε)))) := by
        gcongr; exact h
    _ = _ := by ring
