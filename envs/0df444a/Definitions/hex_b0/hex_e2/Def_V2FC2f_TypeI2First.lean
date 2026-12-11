-- Prove2me | Definitions.hex_b0.hex_e2.Def_V2FC2f_TypeI2First
-- name    : V2FC2f_TypeI2First
-- status  : Definition
-- author  : @Barry_Wu
-- created : 2026-12-11T16:37:56.512924+00:00
-- url     : https://prove2.me/theorems/b0e24c60-cbbc-5d6e-83b4-5e972b0ba8d5
-- title:
--   V2FC2f_TypeI2First
-- statement:
--   [H,§6.3.1] First choice Type I2 total

import Mathlib
import Definitions.hex_78.hex_41.Def_V2D_TypeI
import Definitions.hex_c7.hex_c6.Def_V2F_TypeIProof
import Definitions.hex_bd.hex_d5.Def_V2J_TypeITotal
import Definitions.hex_35.hex_b9.Def_V2Xj_FirstChoiceTypeI
import Definitions.hex_4d.hex_47.Def_V2FC2a_FirstChoiceTypeI2
import Definitions.hex_a3.hex_54.Def_V2FC2b_FirstChoiceTypeI2
import Definitions.hex_1e.hex_d7.Def_V2FC2c_FirstChoiceTypeI2
import Definitions.hex_50.hex_08.Def_V2FC2d_FirstChoiceTypeI2b
import Definitions.hex_ea.hex_b3.Def_V2I2E_TypeI2Sum
import Definitions.hex_1f.hex_af.Def_V2I2F_TypeI2Large
import Definitions.hex_d5.hex_0b.Def_TGRZ_TG17_FCParams
open Real Finset
open scoped BigOperators ArithmeticFunction.vonMangoldt

namespace TernaryGoldbach.MinorArcs

variable [Fact TernaryGoldbach.RamareMoebius] [Fact TernaryGoldbach.PlattGRH]

set_option maxHeartbeats 4000000 in
theorem typeI2_first
    (hPsi : ∀ y : ℝ, 0 < y → ∑ n ∈ Icc 1 ⌊y⌋₊, (ArithmeticFunction.vonMangoldt n : ℝ) < 1.03883 * y)
    (hLow : ∀ x : ℝ, 1 ≤ x → Real.log x - Real.log (3 / √2) ≤
      ∑ n ∈ Icc 1 ⌊x⌋₊, (ArithmeticFunction.vonMangoldt n : ℝ) / n)
    (hA14 : ∀ y : ℝ, 2.5e7 ≤ y → ∑ n ∈ Icc 1 ⌊y⌋₊, (ArithmeticFunction.vonMangoldt n : ℝ) ≤ 1.0004 * y)
    (hA17 : ∀ y : ℝ, 2.5e7 ≤ y → ∑ n ∈ Icc 1 ⌊y⌋₊, (ArithmeticFunction.vonMangoldt n : ℝ) * n < 1.0008 * y ^ 2 / 2)
    (hDiv : ∀ x : ℝ, 1 ≤ x → ∑ n ∈ Icc 1 ⌊x⌋₊, (ArithmeticFunction.vonMangoldt n : ℝ) / n ≤ Real.log x)
    {α δ T : ℝ} {a : ℤ} {q : ℕ} (hT : 6e6 ≤ T)
    (h : Approx2 α (T ^ 3) δ a q (3 / 4 * T ^ 2)) (hqT : (q : ℝ) ≤ T / 6) :
    ‖typeI2 α (T ^ 3) (U1 T (delta0 δ * q)) (V1 T)‖ ≤
      2.5106 * (T ^ 3 / √(delta0 δ * q)) + 2.8 * (2 * T ^ 3 / (delta0 δ * Nat.totient q)) +
        (15.267 * Real.log (delta0 δ * q) + 21.46) * (2 * T ^ 3 / (delta0 δ * q)) +
        0.556 * (T ^ 2 * √T) := by
  obtain ⟨hδq, ht2, htT⟩ := first_choice_t hT h hqT
  have hq : 1 ≤ q := h.1
  set t := delta0 δ * q with ht
  have hT0 : 0 < T := by linarith
  have ht0 : 0 < t := by linarith
  have hsT := sqrt_ge_2449 hT
  have hU := U1_ge hT ht0 htT
  have hU1 : (1 : ℝ) ≤ U1 T t := le_trans (by nlinarith) hU
  have hV1 := V1_ge hT0
  have hV2 := V1_le hT0
  have hUV := U1V1_le hT0 ht0
  have hUVx : (U1 T t : ℝ) * V1 T ≤ T ^ 3 := by
    refine hUV.trans (div_le_self (by positivity) ?_)
    have : (1 : ℝ) ≤ √t := by
      rw [show (1 : ℝ) = √1 by simp]; exact Real.sqrt_le_sqrt (by linarith)
    linarith
  have hqV : (q : ℝ) * V1 T ≤ 3 / 4 * T ^ 2 := by nlinarith
  have hQV : 16 * (V1 T : ℝ) ≤ 3 / 4 * T ^ 2 := by nlinarith
  have hV2e6 : (2.5e7 : ℝ) ≤ V1 T := by linarith
  have hmu := typeI2_mu_first (δ := δ) hT hq ht2 htT
  have hc0 := typeI2_c0_first hT hq hqT ht2 htT
  rw [← ht] at hmu
  have hlt0 : 0 ≤ Real.log t := Real.log_nonneg (by linarith)
  have hX : 0 ≤ 2 * T ^ 3 / t := by positivity
  have hS : 0 ≤ T ^ 3 / √t := by positivity
  have hK : 0 ≤ T ^ 2 * √T := by positivity
  by_cases hδ : |δ| ≤ 1 / (2 * c₂)
  · have hle := typeI2_le_small hA14 hA17 hDiv h (by positivity) hqV hQV hU1 hV2e6 hUVx hδ
    have hrest := typeI2_small_rest_first hT hq hqT ht2 htT
    refine hle.trans ?_
    nlinarith
  · push Not at hδ
    have hle := typeI2_le_large hPsi hLow hA14 hA17 hDiv (ε := 0.07) h (by positivity) hqV hQV hU1 hV2e6 hUVx hδ.le
      (by norm_num) (by norm_num)
    have hrest := typeI2_large_rest_first hT hq hqT ht2 htT hδ.le
    simp only [] at hrest
    refine hle.trans ?_
    nlinarith

end TernaryGoldbach.MinorArcs


