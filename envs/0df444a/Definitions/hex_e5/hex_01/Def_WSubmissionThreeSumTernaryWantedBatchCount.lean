-- Prove2me | Definitions.hex_e5.hex_01.Def_WSubmissionThreeSumTernaryWantedBatchCount
-- name    : WSubmissionThreeSumTernaryWantedBatchCount
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-14T09:53:02.078478+00:00
-- url     : https://prove2.me/theorems/e50154bc-12c8-5712-93ea-f1a2536d500e
-- title:
--   W module Submission.ThreeSum.TernaryWantedBatchCount
-- statement:
--   Deterministic integer 3SUM in O(n^1.9202794081847461) word-RAM time: a single word-RAM program decides 3SUM on every instance, and for every kappa its running time is O(n^r) with r = 19202794081847461/10^16 on inputs of polynomial magnitude, for all sufficiently large word sizes. The internal threshold is 1920279408184742288378697551909589122/10^36, strictly below the stated rational. mvp593/math 3sum.
-- source:
--   mvp593/math 3sum/publish (Apache-2.0; Wang Jiong-han weighted cache, c0ldzy17/floration ternary construction, Wharton/Bojnal; benchmark Alman-Vassilevska Williams via Anthropic). Lean v4.33.1 native. Internal exponent 1920279408184742288378697551909589122/10^36; mission specialization at 19202794081847461/10^16 by norm_num.

import Definitions.hex_61.hex_15.Def_WSubmissionThreeSumLightTernaryWantedBatch
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

namespace ThreeSum.TernaryWantedBatchCount
open LightTernaryWantedBatch TernaryWantedLittleEndian LightTernaryWantedCanonical

def count (p R S J : ℕ) (raws : List ℤ) (words maps : List ℕ)
    (targets : ℕ → ℤ) : ℕ → ℕ
  | 0 => 0
  | n+1 => count p R S J raws words maps targets n+
      (wantedCodes (p : ℤ) raws words maps J (targets n) R S 0 1 0 1).length

theorem rows_length (p R S J : ℕ) (raws : List ℤ) (words maps : List ℕ)
    (targets : ℕ → ℤ) (positions : ℕ → ℕ) (n : ℕ) :
    (rows p R S J raws words maps targets positions n).length=
      3*count p R S J raws words maps targets n := by
  induction n with
  | zero => simp [rows,count]
  | succ n ih => simp only [rows,List.length_append,rowCells_length,count,ih]; omega

theorem count_le (p R S J C : ℕ) (raws : List ℤ) (words maps : List ℕ)
    (targets : ℕ → ℤ) (positions : ℕ → ℕ)
    (hcap : ∀ x, (TernaryWantedRadix.localBucket (p : ℤ) raws x).length≤C) (n : ℕ) :
    count p R S J raws words maps targets n≤n*C^J := by
  have hh := LightTernaryWantedBatch.rows_length_le p R S J C raws words maps targets positions hcap n
  rw [rows_length] at hh
  nlinarith

theorem divide_count (p R S J : ℕ) (raws : List ℤ) (words maps : List ℕ)
    (targets : ℕ → ℤ) (positions : ℕ → ℕ) (n : ℕ) :
    (rows p R S J raws words maps targets positions n).length/3=
      count p R S J raws words maps targets n := by
  rw [rows_length,Nat.mul_div_right _ (by decide : 0<3)]

end ThreeSum.TernaryWantedBatchCount
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/


