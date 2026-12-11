-- Prove2me | Definitions.hex_a3.hex_54.Def_V2FC2b_FirstChoiceTypeI2
-- name    : V2FC2b_FirstChoiceTypeI2
-- status  : Definition
-- author  : @Barry_Wu
-- created : 2026-12-11T16:20:25.116035+00:00
-- url     : https://prove2.me/theorems/a354a179-4c90-56cb-b937-dea08440f3f0
-- title:
--   V2FC2b_FirstChoiceTypeI2
-- statement:
--   [H,§6.3.1] First choice Type I2 part B

import Mathlib
import Definitions.hex_78.hex_41.Def_V2D_TypeI
import Definitions.hex_66.hex_3e.Def_V2E_BlockSums
import Definitions.hex_c7.hex_c6.Def_V2F_TypeIProof
import Definitions.hex_8e.hex_27.Def_V2I0_EtaNormBound
import Definitions.hex_35.hex_b9.Def_V2Xj_FirstChoiceTypeI
import Definitions.hex_d5.hex_0b.Def_TGRZ_TG17_FCParams
import Definitions.hex_4d.hex_47.Def_V2FC2a_FirstChoiceTypeI2
import Definitions.hex_ea.hex_b3.Def_V2I2E_TypeI2Sum

/-! First choice Type I2, part B (c₀ = 31.521). -/

open Real

namespace TernaryGoldbach.MinorArcs

set_option maxHeartbeats 1600000 in
/-- The rest of `S_{I,2}` for `|δ| ≤ 1/2c₂` ([H, (6.13)]) at the parameters:
`≤ 2.216 x/√t + 1.8339 · 2x/t + 0.0429 x^{5/6}`. -/
theorem typeI2_small_rest_first {T t : ℝ} {q : ℕ} (hT : 6e6 ≤ T) (hq : 1 ≤ q)
    (hqT : (q : ℝ) ≤ T / 6) (ht2 : 2 ≤ t) (htT : t ≤ T / 3) :
    1.0004 * coefUV (cPlus (T ^ 3) (U1 T t) (V1 T)) * ((U1 T t : ℝ) * V1 T) +
        1.0004 * coefQ (T ^ 3) q (U1 T t) (V1 T) (cPlus (T ^ 3) (U1 T t) (V1 T)) * (3 / 4 * T ^ 2) ≤
      2.216 * (T ^ 3 / √t) + 1.8339 * (2 * T ^ 3 / t) + 0.0429 * (T ^ 2 * √T) := by
  have hT0 : 0 < T := by linarith
  have ht0 : 0 < t := by linarith
  have hst : 0 < √t := Real.sqrt_pos.2 ht0
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hsT := sqrt_ge_2449 hT
  obtain ⟨hc1, hc2⟩ := cPlus_first hT ht0
  have hc3 := cPlus_le_296 hT ht2
  have hsc := sqrt_cPlus_first hT ht0
  set c := cPlus (T ^ 3) (U1 T t) (V1 T)
  obtain ⟨hc2a, hc2b⟩ := c₂_bounds
  obtain ⟨hc0a, hc0b⟩ := sqrt_c₀_bounds
  have hpi := Real.pi_gt_d6
  have he' := Real.exp_one_gt_d9
  have hUV := U1V1_le hT0 ht0
  have hUV0 : (0 : ℝ) ≤ (U1 T t : ℝ) * V1 T := by positivity
  -- `coefUV c ≤ 4.4295 + 7.2886/√t`.
  have hcoef : coefUV c ≤ 4.4295 + 7.2886 / √t := by
    unfold coefUV
    have h1 : √(c₀ * c) = √c₀ * √c := Real.sqrt_mul (by norm_num [c₀]) c
    rw [h1]
    have h2 : 2 * (√c₀ * √c) / π ≤ 3.6014 * (1 + 1.3863 / √t) := by
      rw [div_le_iff₀ (by linarith)]
      have hm : √c₀ * √c ≤ 5.6144 * (1 + 1.3863 / √t) :=
        mul_le_mul hc0b hsc (Real.sqrt_nonneg _) (by norm_num)
      have ha : 0 ≤ 1 + 1.3863 / √t := by positivity
      have : 3.6014 * (1 + 1.3863 / √t) * 3.141592 ≤ 3.6014 * (1 + 1.3863 / √t) * π :=
        mul_le_mul_of_nonneg_left hpi.le (by positivity)
      nlinarith
    have h3 : 3 * c / (2 * c₂ * rexp 1) ≤ 0.82807 * (1 + 2.7726 / √t) := by
      rw [div_le_iff₀ (by positivity)]
      have h1 : 2 * 0.6664 * 2.7182818283 ≤ 2 * c₂ * rexp 1 := by
        have : (0.6664 : ℝ) ≤ c₂ := by linarith
        gcongr
      have ha : 0 ≤ 1 + 2.7726 / √t := by positivity
      have h2 : 0.82807 * (1 + 2.7726 / √t) * (2 * 0.6664 * 2.7182818283) ≤
          0.82807 * (1 + 2.7726 / √t) * (2 * c₂ * rexp 1) :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
      nlinarith
    have e : 3.6014 * (1 + 1.3863 / √t) + 0.82807 * (1 + 2.7726 / √t) =
        4.42947 + (3.6014 * 1.3863 + 0.82807 * 2.7726) / √t := by ring
    have h4 : (3.6014 * 1.3863 + 0.82807 * 2.7726 : ℝ) ≤ 7.2886 := by norm_num
    have h5 : (3.6014 * 1.3863 + 0.82807 * 2.7726) / √t ≤ 7.2886 / √t :=
      div_le_div_of_nonneg_right h4 hst.le
    linarith
  have hB3 : 1.0004 * coefUV c * ((U1 T t : ℝ) * V1 T) ≤ 2.216 * (T ^ 3 / √t) + 1.8339 * (2 * T ^ 3 / t) := by
    have hcu0 : 0 ≤ coefUV c := coefUV_nonneg (by linarith)
    have hss : √t * √t = t := Real.mul_self_sqrt ht0.le
    calc 1.0004 * coefUV c * ((U1 T t : ℝ) * V1 T) ≤ 1.0004 * (4.4295 + 7.2886 / √t) * (T ^ 3 / (2 * √t)) := by
          gcongr
      _ = 1.0004 * 4.4295 / 2 * (T ^ 3 / √t) + 1.0004 * 7.2886 / 4 * (2 * T ^ 3 / (√t * √t)) := by
          field_simp; ring
      _ = 1.0004 * 4.4295 / 2 * (T ^ 3 / √t) + 1.0004 * 7.2886 / 4 * (2 * T ^ 3 / t) := by
          rw [hss]
      _ ≤ _ := by
          have : 0 ≤ T ^ 3 / √t := by positivity
          have : 0 ≤ 2 * T ^ 3 / t := by positivity
          gcongr <;> norm_num
  -- `coefQ ≤ 0.03967 √T + 41.876`.
  have hlog := log_le_sqrt_sharp hT
  have hU2 : (U1 T t : ℝ) ≤ 0.0786 * T ^ 2 := by
    refine (U1_le (T := T) ht0).trans ?_
    have h1 : √2 ≤ √t := Real.sqrt_le_sqrt ht2
    have h2 : 1.4142 ≤ √2 := by rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
    rw [div_le_iff₀ (by positivity)]
    have : 0 ≤ T ^ 2 := by positivity
    nlinarith
  have hU := U1_ge hT ht0 htT
  have hU0 : (0 : ℝ) < U1 T t := lt_of_lt_of_le (by positivity) hU
  have hV2 := V1_le hT0
  have hV1 := V1_ge hT0
  have hη := eta2'L1_le
  have hη0 := eta2'L1_pos
  have hcQ : coefQ (T ^ 3) q (U1 T t) (V1 T) c ≤ 0.03967 * √T + 41.876 := by
    unfold coefQ
    have hs1 : √(c₀ * c) ≤ 9.734 := by
      rw [Real.sqrt_le_left (by norm_num)]
      have : c₀ = 31.521 := rfl
      rw [this]; nlinarith
    have hs1' : √(c₀ * c) / π ≤ 3.0985 := by rw [div_le_iff₀ (by linarith)]; nlinarith
    have hs10 : 0 ≤ √(c₀ * c) / π := by positivity
    have hlp : logPlus (2 * U1 T t / q) ≤ 0.0128 * √T := by
      have h1 : 2 * (U1 T t : ℝ) / q ≤ T ^ 2 := by
        rw [div_le_iff₀ hq0]; nlinarith
      refine (logPlus_le_log_of_le (by positivity) h1 (by nlinarith)).trans ?_
      rw [Real.log_pow]; push_cast; linarith
    have hel : 1 / rexp 1 ≤ 0.3679 := by
      rw [div_le_iff₀ (Real.exp_pos 1)]; linarith
    have hmax : max 1 (Real.log (c₀ * rexp 3 * q ^ 2 * V1 T / (4 * π * eta2'L1 * T ^ 3))) = 1 := by
      refine max_eq_left ?_
      have he := Real.exp_one_lt_d9
      have he3 : rexp 3 ≤ 20.1 := by
        calc rexp 3 = rexp 1 ^ 3 := by rw [← Real.exp_nat_mul]; norm_num
          _ ≤ 2.7182818286 ^ 3 := pow_le_pow_left₀ (Real.exp_pos 1).le he.le 3
          _ ≤ 20.1 := by norm_num
      have hη5 : (5.5 : ℝ) ≤ eta2'L1 := by unfold eta2'L1; have := Real.log_two_gt_d9; linarith
      have harg : c₀ * rexp 3 * q ^ 2 * V1 T / (4 * π * eta2'L1 * T ^ 3) ≤ 2 := by
        rw [div_le_iff₀ (by positivity)]
        have : (q : ℝ) ^ 2 ≤ T ^ 2 / 36 := by nlinarith
        have : c₀ * rexp 3 * q ^ 2 * V1 T ≤ 32 * 20.1 * (T ^ 2 / 36) * (9 * T / 2) := by
          have : c₀ ≤ 32 := by norm_num [c₀]
          gcongr
        have : 2 * (4 * 3.141592 * 5.5 * T ^ 3) ≤ 2 * (4 * π * eta2'L1 * T ^ 3) := by gcongr
        nlinarith [pow_pos hT0 3]
      have := Real.log_le_sub_one_of_pos (show 0 < c₀ * rexp 3 * q ^ 2 * V1 T / (4 * π * eta2'L1 * T ^ 3) by
        have : (0 : ℝ) < c₀ := by norm_num [c₀]
        have : (0 : ℝ) < V1 T := by linarith
        positivity)
      linarith
    rw [hmax]
    have h3 : 2 * √(3 * c₀ * c) / π ≤ 10.733 := by
      rw [div_le_iff₀ (by linarith)]
      have : √(3 * c₀ * c) ≤ 16.859 := by
        rw [Real.sqrt_le_left (by norm_num)]
        have : c₀ = 31.521 := rfl
        rw [this]; nlinarith
      nlinarith
    have h4 : 3 * c / (2 * c₂) ≤ 6.6641 := by rw [div_le_iff₀ (by positivity)]; nlinarith
    have h5 : 55 * c₀ * c₂ / (6 * π ^ 2) ≤ 19.808 := by
      rw [c₂_identity', div_le_iff₀ (by linarith)]; nlinarith
    have h6 : 2 * eta2'L1 / π ≤ 3.5304 := by rw [div_le_iff₀ (by linarith)]; nlinarith
    have : √(c₀ * c) / π * (logPlus (2 * U1 T t / q) + 1 / rexp 1) ≤ 3.0985 * (0.0128 * √T + 0.3679) := by
      have : 0 ≤ logPlus (2 * U1 T t / q) := logPlus_nonneg _
      gcongr
    nlinarith
  have hB4 : 1.0004 * coefQ (T ^ 3) q (U1 T t) (V1 T) c * (3 / 4 * T ^ 2) ≤ 0.0429 * (T ^ 2 * √T) := by
    have h0 : 0 ≤ coefQ (T ^ 3) q (U1 T t) (V1 T) c := coefQ_nonneg _ _ _ _ (by linarith)
    calc 1.0004 * coefQ (T ^ 3) q (U1 T t) (V1 T) c * (3 / 4 * T ^ 2)
        ≤ 1.0004 * (0.03967 * √T + 41.876) * (3 / 4 * T ^ 2) := by gcongr
      _ ≤ 0.0429 * (T ^ 2 * √T) := by
          have : 2449 * T ^ 2 ≤ T ^ 2 * √T := by nlinarith [pow_pos hT0 2]
          nlinarith [pow_pos hT0 2]
  linarith


end TernaryGoldbach.MinorArcs


