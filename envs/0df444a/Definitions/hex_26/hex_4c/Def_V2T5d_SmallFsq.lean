-- Prove2me | Definitions.hex_26.hex_4c.Def_V2T5d_SmallFsq
-- name    : V2T5d_SmallFsq
-- status  : Definition
-- author  : @Barry_Wu
-- created : 2026-12-11T23:32:47.394473+00:00
-- url     : https://prove2.me/theorems/264cefcf-2e53-561a-ad5f-24240b5ae79c
-- title:
--   V2T5d_SmallFsq
-- statement:
--   [H, p.83] chk_prop: f(n) bound for all n < 200

import Mathlib
import Definitions.hex_f9.hex_fb.Def_V2T5a_SmallFsq
import Definitions.hex_0d.hex_ca.Def_V2T5b_SmallFsq
import Definitions.hex_92.hex_a6.Def_V2T5b2_SmallFsq
import Definitions.hex_3e.hex_26.Def_V2T5c_SmallFsq

open Finset
open ArithmeticFunction (moebius sigma)
open scoped ArithmeticFunction.Moebius ArithmeticFunction.sigma LSeries.notation

namespace TernaryGoldbach.Prelim.Small

theorem chk_prop {n : ℕ} (hn : n < 200) :
    Qc n + (n : ℚ) ^ 2 / 2 * Sc n ≤ 127 / 100 * n ∧
      Qc n + ((n : ℚ) + 1) ^ 2 / 2 * Sc n ≤ 127 / 100 * (n + 1) := by
  have unpack : ∀ {m : ℕ}, chkN m = true → Qc m + (m : ℚ) ^ 2 / 2 * Sc m ≤ 127 / 100 * m ∧
      Qc m + ((m : ℚ) + 1) ^ 2 / 2 * Sc m ≤ 127 / 100 * (m + 1) := by
    intro m h
    simp only [chkN, Bool.and_eq_true, decide_eq_true_eq] at h
    exact h
  have two_case : Qc 2 + ((2 : ℕ) : ℚ) ^ 2 / 2 * Sc 2 ≤ 127 / 100 * (2 : ℕ) ∧
      Qc 2 + (((2 : ℕ) : ℚ) + 1) ^ 2 / 2 * Sc 2 ≤ 127 / 100 * ((2 : ℕ) + 1) := by
    have h1 := Sc_two
    rw [Qc_two]
    push_cast
    constructor <;> linarith
  rcases (show (0 ≤ n ∧ n < 4) ∨ (4 ≤ n ∧ n < 8) ∨ (8 ≤ n ∧ n < 12) ∨ (12 ≤ n ∧ n < 16) ∨ (16 ≤ n ∧ n < 20) ∨ (20 ≤ n ∧ n < 24) ∨ (24 ≤ n ∧ n < 28) ∨ (28 ≤ n ∧ n < 32) ∨ (32 ≤ n ∧ n < 36) ∨ (36 ≤ n ∧ n < 40) ∨ (40 ≤ n ∧ n < 44) ∨ (44 ≤ n ∧ n < 48) ∨ (48 ≤ n ∧ n < 52) ∨ (52 ≤ n ∧ n < 56) ∨ (56 ≤ n ∧ n < 60) ∨ (60 ≤ n ∧ n < 64) ∨ (64 ≤ n ∧ n < 68) ∨ (68 ≤ n ∧ n < 72) ∨ (72 ≤ n ∧ n < 76) ∨ (76 ≤ n ∧ n < 80) ∨ (80 ≤ n ∧ n < 84) ∨ (84 ≤ n ∧ n < 88) ∨ (88 ≤ n ∧ n < 92) ∨ (92 ≤ n ∧ n < 96) ∨ (96 ≤ n ∧ n < 100) ∨ (100 ≤ n ∧ n < 104) ∨ (104 ≤ n ∧ n < 108) ∨ (108 ≤ n ∧ n < 112) ∨ (112 ≤ n ∧ n < 116) ∨ (116 ≤ n ∧ n < 120) ∨ (120 ≤ n ∧ n < 124) ∨ (124 ≤ n ∧ n < 128) ∨ (128 ≤ n ∧ n < 132) ∨ (132 ≤ n ∧ n < 136) ∨ (136 ≤ n ∧ n < 140) ∨ (140 ≤ n ∧ n < 144) ∨ (144 ≤ n ∧ n < 148) ∨ (148 ≤ n ∧ n < 152) ∨ (152 ≤ n ∧ n < 156) ∨ (156 ≤ n ∧ n < 160) ∨ (160 ≤ n ∧ n < 164) ∨ (164 ≤ n ∧ n < 168) ∨ (168 ≤ n ∧ n < 172) ∨ (172 ≤ n ∧ n < 176) ∨ (176 ≤ n ∧ n < 180) ∨ (180 ≤ n ∧ n < 184) ∨ (184 ≤ n ∧ n < 188) ∨ (188 ≤ n ∧ n < 192) ∨ (192 ≤ n ∧ n < 196) ∨ (196 ≤ n ∧ n < 200) by omega) with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · rcases (show n = 2 ∨ n ≠ 2 by omega) with h2 | h2
    · subst h2; exact two_case
    · exact unpack (chk_0 n (mem_erase.2 ⟨h2, mem_Ico.2 h⟩))
  · exact unpack (chk_4 n (mem_Ico.2 h))
  · exact unpack (chk_8 n (mem_Ico.2 h))
  · exact unpack (chk_12 n (mem_Ico.2 h))
  · exact unpack (chk_16 n (mem_Ico.2 h))
  · exact unpack (chk_20 n (mem_Ico.2 h))
  · exact unpack (chk_24 n (mem_Ico.2 h))
  · exact unpack (chk_28 n (mem_Ico.2 h))
  · exact unpack (chk_32 n (mem_Ico.2 h))
  · exact unpack (chk_36 n (mem_Ico.2 h))
  · exact unpack (chk_40 n (mem_Ico.2 h))
  · exact unpack (chk_44 n (mem_Ico.2 h))
  · exact unpack (chk_48 n (mem_Ico.2 h))
  · exact unpack (chk_52 n (mem_Ico.2 h))
  · exact unpack (chk_56 n (mem_Ico.2 h))
  · exact unpack (chk_60 n (mem_Ico.2 h))
  · exact unpack (chk_64 n (mem_Ico.2 h))
  · exact unpack (chk_68 n (mem_Ico.2 h))
  · exact unpack (chk_72 n (mem_Ico.2 h))
  · exact unpack (chk_76 n (mem_Ico.2 h))
  · exact unpack (chk_80 n (mem_Ico.2 h))
  · exact unpack (chk_84 n (mem_Ico.2 h))
  · exact unpack (chk_88 n (mem_Ico.2 h))
  · exact unpack (chk_92 n (mem_Ico.2 h))
  · exact unpack (chk_96 n (mem_Ico.2 h))
  · exact unpack (chk_100 n (mem_Ico.2 h))
  · exact unpack (chk_104 n (mem_Ico.2 h))
  · exact unpack (chk_108 n (mem_Ico.2 h))
  · exact unpack (chk_112 n (mem_Ico.2 h))
  · exact unpack (chk_116 n (mem_Ico.2 h))
  · exact unpack (chk_120 n (mem_Ico.2 h))
  · exact unpack (chk_124 n (mem_Ico.2 h))
  · exact unpack (chk_128 n (mem_Ico.2 h))
  · exact unpack (chk_132 n (mem_Ico.2 h))
  · exact unpack (chk_136 n (mem_Ico.2 h))
  · exact unpack (chk_140 n (mem_Ico.2 h))
  · exact unpack (chk_144 n (mem_Ico.2 h))
  · exact unpack (chk_148 n (mem_Ico.2 h))
  · exact unpack (chk_152 n (mem_Ico.2 h))
  · exact unpack (chk_156 n (mem_Ico.2 h))
  · exact unpack (chk_160 n (mem_Ico.2 h))
  · exact unpack (chk_164 n (mem_Ico.2 h))
  · exact unpack (chk_168 n (mem_Ico.2 h))
  · exact unpack (chk_172 n (mem_Ico.2 h))
  · exact unpack (chk_176 n (mem_Ico.2 h))
  · exact unpack (chk_180 n (mem_Ico.2 h))
  · exact unpack (chk_184 n (mem_Ico.2 h))
  · exact unpack (chk_188 n (mem_Ico.2 h))
  · exact unpack (chk_192 n (mem_Ico.2 h))
  · exact unpack (chk_196 n (mem_Ico.2 h))


end TernaryGoldbach.Prelim.Small


