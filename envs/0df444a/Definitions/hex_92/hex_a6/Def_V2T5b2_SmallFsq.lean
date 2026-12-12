-- Prove2me | Definitions.hex_92.hex_a6.Def_V2T5b2_SmallFsq
-- name    : V2T5b2_SmallFsq
-- status  : Definition
-- author  : @Barry_Wu
-- created : 2026-12-11T23:25:47.012671+00:00
-- url     : https://prove2.me/theorems/92a66834-64c8-54bc-88be-254a38875752
-- title:
--   V2T5b2_SmallFsq
-- statement:
--   [H, p.83] kernel check of f(n) for 100 <= n < 200

import Mathlib
import Definitions.hex_f9.hex_fb.Def_V2T5a_SmallFsq

open Finset
open ArithmeticFunction (moebius sigma)
open scoped ArithmeticFunction.Moebius ArithmeticFunction.sigma LSeries.notation

namespace TernaryGoldbach.Prelim.Small

theorem chk_100 : ∀ n ∈ Ico 100 104, chkN n = true := by decide +kernel

theorem chk_104 : ∀ n ∈ Ico 104 108, chkN n = true := by decide +kernel

theorem chk_108 : ∀ n ∈ Ico 108 112, chkN n = true := by decide +kernel

theorem chk_112 : ∀ n ∈ Ico 112 116, chkN n = true := by decide +kernel

theorem chk_116 : ∀ n ∈ Ico 116 120, chkN n = true := by decide +kernel

theorem chk_120 : ∀ n ∈ Ico 120 124, chkN n = true := by decide +kernel

theorem chk_124 : ∀ n ∈ Ico 124 128, chkN n = true := by decide +kernel

theorem chk_128 : ∀ n ∈ Ico 128 132, chkN n = true := by decide +kernel

theorem chk_132 : ∀ n ∈ Ico 132 136, chkN n = true := by decide +kernel

theorem chk_136 : ∀ n ∈ Ico 136 140, chkN n = true := by decide +kernel

theorem chk_140 : ∀ n ∈ Ico 140 144, chkN n = true := by decide +kernel

theorem chk_144 : ∀ n ∈ Ico 144 148, chkN n = true := by decide +kernel

theorem chk_148 : ∀ n ∈ Ico 148 152, chkN n = true := by decide +kernel

theorem chk_152 : ∀ n ∈ Ico 152 156, chkN n = true := by decide +kernel

theorem chk_156 : ∀ n ∈ Ico 156 160, chkN n = true := by decide +kernel

theorem chk_160 : ∀ n ∈ Ico 160 164, chkN n = true := by decide +kernel

theorem chk_164 : ∀ n ∈ Ico 164 168, chkN n = true := by decide +kernel

theorem chk_168 : ∀ n ∈ Ico 168 172, chkN n = true := by decide +kernel

theorem chk_172 : ∀ n ∈ Ico 172 176, chkN n = true := by decide +kernel

theorem chk_176 : ∀ n ∈ Ico 176 180, chkN n = true := by decide +kernel

theorem chk_180 : ∀ n ∈ Ico 180 184, chkN n = true := by decide +kernel

theorem chk_184 : ∀ n ∈ Ico 184 188, chkN n = true := by decide +kernel

theorem chk_188 : ∀ n ∈ Ico 188 192, chkN n = true := by decide +kernel

theorem chk_192 : ∀ n ∈ Ico 192 196, chkN n = true := by decide +kernel

theorem chk_196 : ∀ n ∈ Ico 196 200, chkN n = true := by decide +kernel

end TernaryGoldbach.Prelim.Small


