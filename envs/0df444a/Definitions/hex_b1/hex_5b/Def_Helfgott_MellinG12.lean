-- Prove2me | Definitions.hex_b1.hex_5b.Def_Helfgott_MellinG12
-- name    : Helfgott_MellinG12
-- status  : Definition
-- author  : @Barry_Wu
-- created : 2026-12-05T14:02:29.196858+00:00
-- url     : https://prove2.me/theorems/b15bac67-aca7-5ebd-901a-796e8cb077cc
-- title:
--   Mellin core MellinG12
-- statement:
--   External Lean formalization core, split part.
-- source:
--   calr3/ternary-goldbach, split for compile budget

import Mathlib
import Definitions.hex_16.hex_71.Def_Helfgott_EtaSqLogCore
import Definitions.hex_09.hex_6f.Def_Helfgott_MellinF1
import Definitions.hex_d1.hex_23.Def_Helfgott_MellinF2
import Definitions.hex_81.hex_a5.Def_Helfgott_MellinF3
import Definitions.hex_3e.hex_7e.Def_Helfgott_MellinF4
import Definitions.hex_a7.hex_ed.Def_Helfgott_MellinG1
import Definitions.hex_c8.hex_24.Def_Helfgott_MellinG2
import Definitions.hex_cd.hex_06.Def_Helfgott_MellinG3
import Definitions.hex_73.hex_e0.Def_Helfgott_MellinG4
import Definitions.hex_66.hex_aa.Def_Helfgott_MellinG5
import Definitions.hex_c1.hex_a3.Def_Helfgott_MellinG6
import Definitions.hex_e1.hex_a7.Def_Helfgott_MellinG7
import Definitions.hex_20.hex_f1.Def_Helfgott_MellinG8
import Definitions.hex_e6.hex_ed.Def_Helfgott_MellinG9
import Definitions.hex_2b.hex_41.Def_Helfgott_MellinG10

set_option maxHeartbeats 0

open Real MeasureTheory FourierTransform
open scoped ArithmeticFunction.vonMangoldt

namespace TernaryGoldbach.MajorArcs

open TernaryGoldbach.Helfgott (etaPlus)
open TernaryGoldbach.Explicit (Cg aH Z3g ZLg E1g E2g c3g BPz2 VgL Jl SsumG phi1 phi2 cA_sq_le)

theorem exp_ge_taylor {x : ℝ} (hx : 0 ≤ x) (n : ℕ) :
    ∑ i ∈ Finset.range n, x ^ i / i.factorial ≤ Real.exp x := Real.sum_le_exp_of_nonneg hx n


theorem exp_nat_ge (k : ℕ) : (2.7182818283 : ℝ) ^ k ≤ Real.exp k := by
  rw [← Real.exp_one_pow]
  exact pow_le_pow_left₀ (by norm_num) Real.exp_one_gt_d9.le k


theorem exp_split_ge (k : ℕ) {u : ℝ} (hu : 0 ≤ u) (n : ℕ) :
    (2.7182818283 : ℝ) ^ k * ∑ i ∈ Finset.range n, u ^ i / i.factorial ≤ Real.exp (k + u) := by
  rw [Real.exp_add]
  exact mul_le_mul (exp_nat_ge k) (exp_ge_taylor hu n) (Finset.sum_nonneg fun i _ => by positivity)
    (Real.exp_pos _).le


theorem log_le_of_le_exp {x c : ℝ} (hx : 0 < x) (h : x ≤ Real.exp c) : Real.log x ≤ c :=
  (Real.log_le_iff_le_exp hx).2 h


theorem log1400_le : Real.log 1400 ≤ 7.2443 := by
  refine log_le_of_le_exp (by norm_num) ?_
  have h := exp_split_ge 7 (u := 0.2443) (by norm_num) 7
  norm_num [Finset.sum_range_succ, Nat.factorial] at h ⊢; linarith


theorem log_107644_le : Real.log 1.07644e8 ≤ 18.4944 := by
  refine log_le_of_le_exp (by norm_num) ?_
  have h := exp_split_ge 18 (u := 0.4944) (by norm_num) 8
  norm_num [Finset.sum_range_succ, Nat.factorial] at h ⊢; linarith


theorem log_104344_le : Real.log 1.04344e8 ≤ 18.4633 := by
  refine log_le_of_le_exp (by norm_num) ?_
  have h := exp_split_ge 18 (u := 0.4633) (by norm_num) 8
  norm_num [Finset.sum_range_succ, Nat.factorial] at h ⊢; linarith


theorem log125_le : Real.log 1.25 ≤ 0.22315 := by
  refine log_le_of_le_exp (by norm_num) ?_
  have h := exp_split_ge 0 (u := 0.22315) (by norm_num) 7
  norm_num [Finset.sum_range_succ, Nat.factorial] at h ⊢; linarith


theorem log34_le : Real.log (3 / 4) ≤ -0.2876 := by
  refine log_le_of_le_exp (by norm_num) ?_
  have h := Real.exp_bound' (x := 0.2876) (by norm_num) (by norm_num) (n := 6) (by norm_num)
  norm_num [Finset.sum_range_succ, Nat.factorial] at h
  rw [Real.exp_neg, le_inv_comm₀ (by norm_num) (Real.exp_pos _)]
  norm_num; linarith


theorem neg_log0355_le : -Real.log 0.355 ≤ 1.0357 := by
  rw [← Real.log_inv]
  refine log_le_of_le_exp (by norm_num) ?_
  have h := exp_split_ge 1 (u := 0.0357) (by norm_num) 6
  norm_num [Finset.sum_range_succ, Nat.factorial] at h ⊢; linarith


theorem log22_le : Real.log 22 ≤ 3.0911 := by
  refine log_le_of_le_exp (by norm_num) ?_
  have h := exp_split_ge 3 (u := 0.0911) (by norm_num) 6
  norm_num [Finset.sum_range_succ, Nat.factorial] at h ⊢; linarith


theorem log1375_le : Real.log 13.75 ≤ 2.6211 := by
  refine log_le_of_le_exp (by norm_num) ?_
  have h := exp_split_ge 2 (u := 0.6211) (by norm_num) 8
  norm_num [Finset.sum_range_succ, Nat.factorial] at h ⊢; linarith


theorem log300001_le : Real.log 300001 ≤ 12.62 := by
  refine log_le_of_le_exp (by norm_num) ?_
  have h := exp_split_ge 12 (u := 0.62) (by norm_num) 6
  norm_num [Finset.sum_range_succ, Nat.factorial] at h ⊢; linarith


theorem log512_le : Real.log 512 ≤ 6.2384 := by
  refine log_le_of_le_exp (by norm_num) ?_
  have h := exp_split_ge 6 (u := 0.2384) (by norm_num) 7
  norm_num [Finset.sum_range_succ, Nat.factorial] at h ⊢; linarith


theorem log_ratio_23_ge : 1.4696 ≤ Real.log (10 / 2.3) := by
  rw [Real.le_log_iff_exp_le (by norm_num)]
  have h := Real.exp_bound' (x := 0.7348) (by norm_num) (by norm_num) (n := 8) (by norm_num)
  norm_num [Finset.sum_range_succ, Nat.factorial] at h
  have e : Real.exp 1.4696 = Real.exp 0.7348 * Real.exp 0.7348 := by rw [← Real.exp_add]; norm_num
  rw [e]
  have h0 := Real.exp_pos 0.7348
  nlinarith


theorem log_ratio_3_ge : 1.2039 ≤ Real.log (10 / 3) := by
  rw [Real.le_log_iff_exp_le (by norm_num)]
  have h := Real.exp_bound' (x := 0.60195) (by norm_num) (by norm_num) (n := 8) (by norm_num)
  norm_num [Finset.sum_range_succ, Nat.factorial] at h
  have e : Real.exp 1.2039 = Real.exp 0.60195 * Real.exp 0.60195 := by rw [← Real.exp_add]; norm_num
  rw [e]
  have h0 := Real.exp_pos 0.60195
  nlinarith

/-- `log(B'_{T₀+3.48}/0.355) ≤ 213.4` at `T₀ = 10⁸/q`, `2 ≤ q ≤ 3·10⁵`. -/

theorem log9201_le : Real.log 9201 ≤ 9.2 := by
  refine log_le_of_le_exp (by norm_num) ?_
  have h := exp_split_ge 9 (u := 0.2) (by norm_num) 6
  norm_num [Finset.sum_range_succ, Nat.factorial] at h ⊢; linarith


theorem log_1e8p_le : Real.log (1e8 + 25.48) ≤ 18.43 := by
  refine log_le_of_le_exp (by norm_num) ?_
  have h := exp_split_ge 18 (u := 0.43) (by norm_num) 6
  norm_num [Finset.sum_range_succ, Nat.factorial] at h ⊢; linarith


theorem log_125e8p_le : Real.log (1.25 * (1e8 + 14.48)) ≤ 18.65 := by
  refine log_le_of_le_exp (by norm_num) ?_
  have h := exp_split_ge 18 (u := 0.65) (by norm_num) 6
  norm_num [Finset.sum_range_succ, Nat.factorial] at h ⊢; linarith


theorem log_BPz2_le : Real.log (BPz2 (1e8 + 3.48) / 0.355) ≤ 200 := by
  have hT : BPz2 (1e8 + 3.48) ≤ 9201 * (1e8 + 25.48) * (1.25 * (1e8 + 14.48)) ^ 9 := by
    unfold BPz2
    rw [abs_of_pos (by norm_num : (0:ℝ) < 1e8 + 3.48)]
    norm_num
  have hpos : (0:ℝ) < 9201 * (1e8 + 25.48) * (1.25 * (1e8 + 14.48)) ^ 9 := by positivity
  have hB0 : 0 < BPz2 (1e8 + 3.48) := by unfold BPz2; positivity
  refine (Real.log_le_log (div_pos hB0 (by norm_num)) (div_le_div_of_nonneg_right hT (by norm_num))).trans ?_
  rw [Real.log_div hpos.ne' (by norm_num), Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
  have := log9201_le
  have := log_1e8p_le
  have := log_125e8p_le
  have := neg_log0355_le
  push_cast
  linarith


theorem log_BPz2_zero_le : Real.log (BPz2 0 / 0.355) ≤ 40 := by
  have hv : BPz2 0 = 9200 * 22 * (1.25 * 11) ^ 9 + 20 * 22 ^ 3 * (1.25 * 11) ^ 2 := by
    unfold BPz2; norm_num
  rw [hv]
  refine log_le_of_le_exp (by norm_num) ?_
  have h := exp_nat_ge 40
  norm_num at h ⊢; linarith


end TernaryGoldbach.MajorArcs


