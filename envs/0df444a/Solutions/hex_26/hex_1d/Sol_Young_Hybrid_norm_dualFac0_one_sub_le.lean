-- Prove2me | solution 1 for Young.Hybrid.norm_dualFac0_one_sub_le
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T17:22:34.34176+00:00
-- url     : https://prove2.me/submissions/43f7f9a2-04e0-4586-90fe-755840f423d0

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
import Definitions.hex_df.hex_77.Def_Young_Hybrid_SepLine
import Definitions.hex_f6.hex_ea.Def_Young_Hybrid_ZSeries
import Theorems.hex_b9.hex_4d.Thm_Young_Hybrid_LFunctionTrivChar_growth
import Theorems.hex_62.hex_d5.Thm_Young_Hybrid_LFunctionTrivChar_line_ne_one
import Theorems.hex_1b.hex_5e.Thm_Young_Hybrid_lineS_re
import Theorems.hex_c8.hex_8f.Thm_Young_Hybrid_norm_H0_le
import Theorems.hex_5b.hex_25.Thm_Young_Hybrid_norm_gammaFac_le
import Theorems.hex_21.hex_ea.Thm_Young_Hybrid_one_sub_lineS
import Mathlib

/-!
# The dual factor on the line `Re s = 1 - ε` (Theorem 1.5, stage E2)

On `s = 1 - ε + iy` the numerator-free dual factor `D₀(s)` is jointly continuous in `(y, u)`
(`continuous_dualFac0_joint`) and bounded uniformly in `u` by `C N^{1-ε} q^{2ε-1} (1 + |y|)^3`
(`norm_dualFac0_one_sub_le`).
-/

open Complex MeasureTheory

namespace Young.Hybrid























end Young.Hybrid



open Complex MeasureTheory
open Young
open Young.Hybrid

/-- **The bound for `D₀` on the line `Re s = 1 - ε`**, uniform in `u`. -/
theorem solution {q M : ℕ} [NeZero q] [NeZero M] (ξ : DirichletCharacter ℂ q)
    {ε : ℝ} (hε : 0 < ε) (hε2 : ε < 1 / 2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (u N y : ℝ), 0 < N →
      ‖dualFac0 q M ξ u N (lineS ε y)‖ ≤ C * N ^ (1 - ε) * (q : ℝ) ^ (2 * ε - 1) * (1 + |y|) ^ 3 := by
  obtain ⟨Cγ, hCγ, hγ⟩ := norm_gammaFac_le hε hε2.le
  obtain ⟨CL, hCL, hL⟩ := LFunctionTrivChar_growth M
  set CH := ((1 - (2 : ℝ) ^ (-ε)) ^ (M.primeFactors.card))⁻¹ ^ 2 with hCH
  have hCH0 : 0 ≤ CH := by
    have : (2 : ℝ) ^ (-ε) < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
    have : 0 ≤ 1 - (2 : ℝ) ^ (-ε) := by linarith
    positivity
  set K := 4 + (1 - 2 * ε)⁻¹ with hK
  have hK0 : 0 ≤ K := by
    have : 0 < 1 - 2 * ε := by linarith
    have : 0 < (1 - 2 * ε)⁻¹ := by positivity
    simp only [hK]; linarith
  refine ⟨Cγ * (CL * (25 * K)) * CH, by positivity, fun u N y hN ↦ ?_⟩
  have hN0 : (N : ℂ) ≠ 0 := ofReal_ne_zero.2 hN.ne'
  have e : dualFac0 q M ξ u N (lineS ε y) =
      (N : ℂ) ^ lineS ε y * ((q : ℂ) ^ (1 - 2 * lineS ε y) * gammaFac (1 - lineS ε y) u) *
        DirichletCharacter.LFunctionTrivChar M (2 * (1 - lineS ε y)) * H0 M ξ u (lineS ε y) := by
    unfold dualFac0 H0; rw [div_eq_mul_inv]
  rw [e, norm_mul, norm_mul, norm_mul, norm_mul]
  -- the pieces
  have h1 : ‖(N : ℂ) ^ lineS ε y‖ = N ^ (1 - ε) := by
    rw [norm_cpow_eq_rpow_re_of_pos hN, lineS_re]
  have h2 : ‖(q : ℂ) ^ (1 - 2 * lineS ε y)‖ = (q : ℝ) ^ (2 * ε - 1) := by
    rw [show ((q : ℂ)) = ((q : ℝ) : ℂ) by push_cast; rfl,
      norm_cpow_eq_rpow_re_of_pos (by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q))]
    congr 1; simp [lineS]; ring
  have h3 : ‖gammaFac (1 - lineS ε y) u‖ ≤ Cγ * (1 + |y|) := by
    rw [one_sub_lineS]
    have := hγ ε (-y) u le_rfl hε2.le
    rw [abs_neg] at this
    refine this.trans ?_
    have : (1 + |u|) ^ (2 * ε - 1) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by linarith [abs_nonneg u]) (by linarith)
    calc Cγ * (1 + |y|) * (1 + |u|) ^ (2 * ε - 1) ≤ Cγ * (1 + |y|) * 1 := by gcongr
      _ = _ := mul_one _
  have h4 : ‖DirichletCharacter.LFunctionTrivChar M (2 * (1 - lineS ε y))‖ ≤
      CL * (25 * K) * (1 + |y|) ^ 2 := by
    set w := 2 * (1 - lineS ε y) with hw
    have hwre : w.re = 2 * ε := by simp [w, lineS]
    have hwim : w.im = -2 * y := by simp [w, lineS]
    refine (hL w (by rw [hwre]; linarith) (LFunctionTrivChar_line_ne_one hε2 y)).trans ?_
    have hn : ‖w‖ ≤ 1 + 2 * |y| := by
      refine (Complex.norm_le_abs_re_add_abs_im w).trans ?_
      rw [hwre, hwim, abs_mul, abs_mul, abs_neg, abs_two, abs_of_pos hε]
      linarith
    have hinv : ‖w - 1‖⁻¹ ≤ (1 - 2 * ε)⁻¹ := by
      have : 1 - 2 * ε ≤ ‖w - 1‖ := by
        have := Complex.abs_re_le_norm (w - 1)
        rw [sub_re, hwre, one_re, abs_of_neg (by linarith)] at this
        linarith
      exact inv_anti₀ (by linarith) this
    have hy : 0 ≤ |y| := abs_nonneg _
    have hy1 : 1 ≤ (1 + |y|) ^ 2 := one_le_pow₀ (by linarith)
    have hinv0 : 0 < (1 - 2 * ε)⁻¹ := by
      have : 0 < 1 - 2 * ε := by linarith
      positivity
    have hK4 : 4 ≤ K := by simp only [hK]; linarith
    have hKi : (1 - 2 * ε)⁻¹ ≤ K := by simp only [hK]; linarith
    have : (1 + ‖w‖) ^ 2 + ‖w - 1‖⁻¹ ≤ 25 * K * (1 + |y|) ^ 2 := by
      have hw0 : 0 ≤ ‖w‖ := norm_nonneg _
      have a : (1 + ‖w‖) ^ 2 ≤ 4 * (1 + |y|) ^ 2 := by nlinarith
      have b : (1 - 2 * ε)⁻¹ ≤ K * (1 + |y|) ^ 2 := by nlinarith
      have c : 4 * (1 + |y|) ^ 2 ≤ K * (1 + |y|) ^ 2 := by nlinarith
      nlinarith
    calc CL * ((1 + ‖w‖) ^ 2 + ‖w - 1‖⁻¹) ≤ CL * (25 * K * (1 + |y|) ^ 2) :=
          mul_le_mul_of_nonneg_left this hCL
      _ = _ := by ring
  have h5 : ‖H0 M ξ u (lineS ε y)‖ ≤ CH := norm_H0_le M ξ u hε (by rw [lineS_re])
  rw [h1, h2]
  have hy : 0 ≤ |y| := abs_nonneg _
  calc N ^ (1 - ε) * ((q : ℝ) ^ (2 * ε - 1) * ‖gammaFac (1 - lineS ε y) u‖) *
        ‖DirichletCharacter.LFunctionTrivChar M (2 * (1 - lineS ε y))‖ * ‖H0 M ξ u (lineS ε y)‖
      ≤ N ^ (1 - ε) * ((q : ℝ) ^ (2 * ε - 1) * (Cγ * (1 + |y|))) *
        (CL * (25 * K) * (1 + |y|) ^ 2) * CH := by gcongr
    _ = _ := by ring
