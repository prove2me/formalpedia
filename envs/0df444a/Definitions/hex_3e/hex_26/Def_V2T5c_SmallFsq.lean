-- Prove2me | Definitions.hex_3e.hex_26.Def_V2T5c_SmallFsq
-- name    : V2T5c_SmallFsq
-- status  : Definition
-- author  : @Barry_Wu
-- created : 2026-12-11T23:17:25.991954+00:00
-- url     : https://prove2.me/theorems/3e26eed0-bb99-5026-bffd-96579313fe10
-- title:
--   V2T5c_SmallFsq
-- statement:
--   [H, p.83] kernel block sums for S(n), n <= 2998

import Mathlib
import Definitions.hex_f9.hex_fb.Def_V2T5a_SmallFsq

open Finset
open ArithmeticFunction (moebius sigma)
open scoped ArithmeticFunction.Moebius ArithmeticFunction.sigma LSeries.notation

namespace TernaryGoldbach.Prelim.Small

theorem blk_0 : ∑ k ∈ Ico 0 250, cq (k + 3) / ((k + 3 : ℕ) : ℚ) ^ 2 ≤ 0.267402529923521 := by
  decide +kernel

theorem blk_1 : ∑ k ∈ Ico 250 500, cq (k + 3) / ((k + 3 : ℕ) : ℚ) ^ 2 ≤ 0.001210860054547 := by
  decide +kernel

theorem blk_2 : ∑ k ∈ Ico 500 750, cq (k + 3) / ((k + 3 : ℕ) : ℚ) ^ 2 ≤ 0.000394161677598 := by
  decide +kernel

theorem blk_3 : ∑ k ∈ Ico 750 1000, cq (k + 3) / ((k + 3 : ℕ) : ℚ) ^ 2 ≤ 0.000203413072564 := by
  decide +kernel

theorem blk_4 : ∑ k ∈ Ico 1000 1250, cq (k + 3) / ((k + 3 : ℕ) : ℚ) ^ 2 ≤ 0.000120212568379 := by
  decide +kernel

theorem blk_5 : ∑ k ∈ Ico 1250 1500, cq (k + 3) / ((k + 3 : ℕ) : ℚ) ^ 2 ≤ 0.000083056752555 := by
  decide +kernel

theorem blk_6 : ∑ k ∈ Ico 1500 1750, cq (k + 3) / ((k + 3 : ℕ) : ℚ) ^ 2 ≤ 0.000056372472530 := by
  decide +kernel

theorem blk_7 : ∑ k ∈ Ico 1750 2000, cq (k + 3) / ((k + 3 : ℕ) : ℚ) ^ 2 ≤ 0.000043287094198 := by
  decide +kernel

theorem blk_8 : ∑ k ∈ Ico 2000 2250, cq (k + 3) / ((k + 3 : ℕ) : ℚ) ^ 2 ≤ 0.000033681963827 := by
  decide +kernel

theorem blk_9 : ∑ k ∈ Ico 2250 2500, cq (k + 3) / ((k + 3 : ℕ) : ℚ) ^ 2 ≤ 0.000027485319689 := by
  decide +kernel

theorem blk_10 : ∑ k ∈ Ico 2500 2750, cq (k + 3) / ((k + 3 : ℕ) : ℚ) ^ 2 ≤ 0.000021766144379 := by
  decide +kernel

theorem blk_11 : ∑ k ∈ Ico 2750 2998, cq (k + 3) / ((k + 3 : ℕ) : ℚ) ^ 2 ≤ 0.000018153962485 := by
  decide +kernel

theorem Sc_two : Sc 2 ≤ 0.267402529923521 + 0.001210860054547 + 0.000394161677598 + 0.000203413072564 + 0.000120212568379 + 0.000083056752555 + 0.000056372472530 + 0.000043287094198 + 0.000033681963827 + 0.000027485319689 + 0.000021766144379 + 0.000018153962485 + 1 / 3000 := by
  have e : Sc 2 = ∑ k ∈ Ico 0 2998, cq (k + 3) / ((k + 3 : ℕ) : ℚ) ^ 2 + 1 / 3000 := by
    rw [Sc, show Mn 2 = 3000 from rfl, ← range_eq_Ico]; norm_num
  rw [e, ← sum_Ico_consecutive _ (show 0 ≤ 250 by norm_num) (show 250 ≤ 2998 by norm_num), ← sum_Ico_consecutive _ (show 250 ≤ 500 by norm_num) (show 500 ≤ 2998 by norm_num), ← sum_Ico_consecutive _ (show 500 ≤ 750 by norm_num) (show 750 ≤ 2998 by norm_num), ← sum_Ico_consecutive _ (show 750 ≤ 1000 by norm_num) (show 1000 ≤ 2998 by norm_num), ← sum_Ico_consecutive _ (show 1000 ≤ 1250 by norm_num) (show 1250 ≤ 2998 by norm_num), ← sum_Ico_consecutive _ (show 1250 ≤ 1500 by norm_num) (show 1500 ≤ 2998 by norm_num), ← sum_Ico_consecutive _ (show 1500 ≤ 1750 by norm_num) (show 1750 ≤ 2998 by norm_num), ← sum_Ico_consecutive _ (show 1750 ≤ 2000 by norm_num) (show 2000 ≤ 2998 by norm_num), ← sum_Ico_consecutive _ (show 2000 ≤ 2250 by norm_num) (show 2250 ≤ 2998 by norm_num), ← sum_Ico_consecutive _ (show 2250 ≤ 2500 by norm_num) (show 2500 ≤ 2998 by norm_num), ← sum_Ico_consecutive _ (show 2500 ≤ 2750 by norm_num) (show 2750 ≤ 2998 by norm_num)]
  linarith [blk_0, blk_1, blk_2, blk_3, blk_4, blk_5, blk_6, blk_7, blk_8, blk_9, blk_10, blk_11]

theorem Qc_two : Qc 2 = 2 := by decide +kernel


end TernaryGoldbach.Prelim.Small


