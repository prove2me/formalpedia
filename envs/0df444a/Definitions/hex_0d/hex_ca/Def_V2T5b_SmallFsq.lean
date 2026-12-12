-- Prove2me | Definitions.hex_0d.hex_ca.Def_V2T5b_SmallFsq
-- name    : V2T5b_SmallFsq
-- status  : Definition
-- author  : @Barry_Wu
-- created : 2026-12-11T23:20:00.325066+00:00
-- url     : https://prove2.me/theorems/0dcad45e-13b0-53dd-b902-3e855f3a0b21
-- title:
--   V2T5b_SmallFsq
-- statement:
--   [H, p.83] kernel check of f(n) <= 1.27n for n < 100

import Mathlib
import Definitions.hex_f9.hex_fb.Def_V2T5a_SmallFsq

open Finset
open ArithmeticFunction (moebius sigma)
open scoped ArithmeticFunction.Moebius ArithmeticFunction.sigma LSeries.notation

namespace TernaryGoldbach.Prelim.Small

theorem chk_0 : ∀ n ∈ (Ico 0 4).erase 2, chkN n = true := by decide +kernel

theorem chk_4 : ∀ n ∈ Ico 4 8, chkN n = true := by decide +kernel

theorem chk_8 : ∀ n ∈ Ico 8 12, chkN n = true := by decide +kernel

theorem chk_12 : ∀ n ∈ Ico 12 16, chkN n = true := by decide +kernel

theorem chk_16 : ∀ n ∈ Ico 16 20, chkN n = true := by decide +kernel

theorem chk_20 : ∀ n ∈ Ico 20 24, chkN n = true := by decide +kernel

theorem chk_24 : ∀ n ∈ Ico 24 28, chkN n = true := by decide +kernel

theorem chk_28 : ∀ n ∈ Ico 28 32, chkN n = true := by decide +kernel

theorem chk_32 : ∀ n ∈ Ico 32 36, chkN n = true := by decide +kernel

theorem chk_36 : ∀ n ∈ Ico 36 40, chkN n = true := by decide +kernel

theorem chk_40 : ∀ n ∈ Ico 40 44, chkN n = true := by decide +kernel

theorem chk_44 : ∀ n ∈ Ico 44 48, chkN n = true := by decide +kernel

theorem chk_48 : ∀ n ∈ Ico 48 52, chkN n = true := by decide +kernel

theorem chk_52 : ∀ n ∈ Ico 52 56, chkN n = true := by decide +kernel

theorem chk_56 : ∀ n ∈ Ico 56 60, chkN n = true := by decide +kernel

theorem chk_60 : ∀ n ∈ Ico 60 64, chkN n = true := by decide +kernel

theorem chk_64 : ∀ n ∈ Ico 64 68, chkN n = true := by decide +kernel

theorem chk_68 : ∀ n ∈ Ico 68 72, chkN n = true := by decide +kernel

theorem chk_72 : ∀ n ∈ Ico 72 76, chkN n = true := by decide +kernel

theorem chk_76 : ∀ n ∈ Ico 76 80, chkN n = true := by decide +kernel

theorem chk_80 : ∀ n ∈ Ico 80 84, chkN n = true := by decide +kernel

theorem chk_84 : ∀ n ∈ Ico 84 88, chkN n = true := by decide +kernel

theorem chk_88 : ∀ n ∈ Ico 88 92, chkN n = true := by decide +kernel

theorem chk_92 : ∀ n ∈ Ico 92 96, chkN n = true := by decide +kernel

theorem chk_96 : ∀ n ∈ Ico 96 100, chkN n = true := by decide +kernel

end TernaryGoldbach.Prelim.Small


