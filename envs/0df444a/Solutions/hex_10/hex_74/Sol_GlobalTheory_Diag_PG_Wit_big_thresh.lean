-- Prove2me | solution 1 for GlobalTheory.Diag.PG.Wit.big_thresh
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T03:12:15.537861+00:00
-- url     : https://prove2.me/submissions/ba464978-c7f7-4eef-8a88-371a0d0e185b

import Mathlib
import Definitions.hex_1b.hex_5a.Def_Formalism_LocalRingCardinality_SpanPowerMembership
import Definitions.hex_6f.hex_03.Def_Formalism_LocalRingCardinality_SpanPowerMembership_RankRecordRowDimensionZero
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_e0.hex_78.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_SecondLabelsNonempty
import Definitions.hex_23.hex_3a.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_SmallHostRootDiscriminantLe
import Theorems.hex_ad.hex_a2.Thm_GlobalTheory_Diag_PG_Wit_charpoly_eq_of_isIso
import Theorems.hex_34.hex_61.Thm_GlobalTheory_Diag_PG_Wit_twoPow_pos
import Theorems.hex_41.hex_82.Thm_GlobalTheory_Diag_PG_Wit_twoPow_mul_twoPow
import Theorems.hex_5c.hex_29.Thm_GlobalTheory_Diag_PG_Wit_twoPow_pow
import Theorems.hex_b8.hex_29.Thm_GlobalTheory_Diag_PG_Wit_P_le
import Theorems.hex_25.hex_bf.Thm_GlobalTheory_Diag_PG_Wit_twoPow_rpow_of_mul_eq
import Theorems.hex_d9.hex_f3.Thm_GlobalTheory_Diag_PG_Wit_twoPow_le_exp
import Theorems.hex_e8.hex_96.Thm_GlobalTheory_Diag_PG_Wit_one_le_P
import Theorems.hex_bf.hex_1c.Thm_GlobalTheory_Diag_PG_Wit_a_thresholds

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Diag GlobalTheory.Diag.PG GlobalTheory.Diag.PG.Wit
open Formalism.BasicNotions Formalism.BasicNotions.Examples₂ NumberField
variable {R : Ranks} {x eps : ℝ} {Del h : ℕ}
namespace GlobalTheory.Diag.PG.Wit
theorem _root_.solution (R : Ranks) (Del h : ℕ) (hm : (R.m : ℝ) = P 119925) (hf : (R.f : ℝ) = P 489601) (hk : (R.k : ℝ) = P 1092000)
    (ht : R.t = 4 * R.k + 1) (hD : (Del : ℝ) = P 32000000) (hh : (h : ℝ) = P 24000000) {v d : ℝ}
    (hv : v ≤ Real.exp (P 600)) (hd : 2 * P 1320000 < d) :
    ThreshNums (P 240000) (1 / 200) R.f R.k (R.N R.m) (4 * (R.k : ℝ) * Del) (2 * (R.m : ℝ) * h) v d := by
  have L : P 240000 ^ ((1 : ℝ) / 200) = P 1200 := twoPow_rpow_of_mul_eq (by norm_num)
  have L3 : P 240000 ^ ((1 : ℝ) / 200 / 3) = P 400 := twoPow_rpow_of_mul_eq (by norm_num)
  have Y : P 240000 ^ ((11 : ℝ) / 2) = P 1320000 := twoPow_rpow_of_mul_eq (by norm_num)
  have q1 : (2 : ℝ) = P 1 := by rw [charpoly_eq_of_isIso]; norm_num
  have q2 : (4 : ℝ) = P 2 := by rw [charpoly_eq_of_isIso]; norm_num
  have big : ∀ n, 27 ≤ n → (100000000 : ℝ) ≤ P n := fun n hn => le_trans (by rw [charpoly_eq_of_isIso]; norm_num) (P_le hn)
  have ex : ∀ a n : ℕ, 27 ≤ n → a ≤ 100000000 → P a ≤ Real.exp (P n) := fun a n hn ha =>
    twoPow_le_exp (le_trans (by exact_mod_cast ha) (big n hn))
  have dbl : ∀ n, n < 1200 → Real.exp (P n) * Real.exp (P n) ≤ Real.exp (P 1200) := fun n hn => by
    rw [← Real.exp_add, ← two_mul, q1, twoPow_mul_twoPow]; exact Real.exp_le_exp.2 (P_le (by omega))
  have four : ∀ n, 4 * P n = P (n + 2) := fun n => by rw [q2, twoPow_mul_twoPow, add_comm]
  have hN : (R.N R.m : ℝ) ≤ P 1211928 := by
    have h1 : R.N R.m ≤ 8 * (R.m * R.k) := by
      have := R.two_le_m; have := R.m_add_three_le_k
      unfold Ranks.N; rw [ht]; nlinarith
    have h2 : (R.N R.m : ℝ) ≤ 8 * (R.m * R.k) := by exact_mod_cast h1
    rwa [hm, hk, show (8 : ℝ) = P 3 by rw [charpoly_eq_of_isIso]; norm_num, twoPow_mul_twoPow, twoPow_mul_twoPow] at h2
  have hN0 : (0 : ℝ) ≤ R.N R.m := by positivity
  have hS : 4 * (R.k : ℝ) * Del = P 33092002 := by rw [hk, hD, q2, twoPow_mul_twoPow, twoPow_mul_twoPow]
  have he : 2 * (R.m : ℝ) * h = P 24119926 := by rw [hm, hh, q1, twoPow_mul_twoPow, twoPow_mul_twoPow]
  have hfN : (R.f : ℝ) * (R.N R.m : ℝ) ^ 2 ≤ P 33092002 := by
    have := twoPow_pos 489601
    calc _ ≤ P 489601 * P 1211928 ^ 2 := by rw [hf]; gcongr
      _ ≤ _ := by rw [twoPow_pow, twoPow_mul_twoPow]; exact P_le (by norm_num)
  obtain ⟨a1, a2⟩ := a_thresholds (x := P 240000) (eps := 1 / 200) (v := v)
    (by rw [bx, L, Y]; exact ex _ _ (by norm_num) (by norm_num))
    (by
      rw [bx, L, Y]
      refine le_trans ?_ (dbl 600 (by norm_num))
      calc _ ≤ P 1320000 * Real.exp (P 600) := mul_le_mul_of_nonneg_left hv (twoPow_pos _).le
        _ ≤ _ := mul_le_mul_of_nonneg_right (ex _ _ (by norm_num) (by norm_num)) (Real.exp_pos _).le)
  refine ⟨lt_of_lt_of_le (by rw [← q1]; norm_num) (P_le (show 1 ≤ 240000 by norm_num)), a1, a2, ?_, ?_, by rwa [Y], ?_⟩
  · rw [L3, Y, hk]
    have := twoPow_pos 1092000; have := twoPow_pos 1320000
    calc _ ≤ P 1092000 * P 1211928 * P 1320000 := by gcongr
      _ ≤ _ := by rw [twoPow_mul_twoPow, twoPow_mul_twoPow]; exact ex _ _ (by norm_num) (by norm_num)
  · rw [bx, L, Y, hS, he]
    have h1 : P 24119926 ≤ P 33092002 := P_le (by norm_num)
    have h2 : P 33092002 + P 24119926 + (R.f : ℝ) * (R.N R.m : ℝ) ^ 2 ≤ P (33092002 + 2) := by
      rw [← four 33092002]; linarith [twoPow_pos 33092002]
    have := twoPow_pos 33092002; have := twoPow_pos 24119926; have := twoPow_pos 1320000
    calc _ ≤ P (33092002 + 2) ^ 2 * P 1320000 ^ 3 := by gcongr
      _ ≤ _ := by rw [twoPow_pow, twoPow_pow, twoPow_mul_twoPow]; exact ex _ _ (by norm_num) (by norm_num)
  · rw [bx, L, L3, hS, four]
    refine le_trans (mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le) (dbl 400 (by norm_num))
    have h1 : P 1211928 ≤ P (33092002 + 2) := P_le (by norm_num)
    have h2 : (R.N R.m : ℝ) + P (33092002 + 2) + 1 ≤ P (33092002 + 2 + 2) := by
      rw [← four (33092002 + 2)]; linarith [one_le_P (33092002 + 2)]
    calc _ ≤ P (33092002 + 2 + 2) * P 240000 := mul_le_mul_of_nonneg_right h2 (twoPow_pos _).le
      _ ≤ _ := by rw [twoPow_mul_twoPow]; exact ex _ _ (by norm_num) (by norm_num)
end GlobalTheory.Diag.PG.Wit
