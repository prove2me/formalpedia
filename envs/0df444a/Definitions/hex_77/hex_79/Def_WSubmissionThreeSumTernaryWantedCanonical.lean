-- Prove2me | Definitions.hex_77.hex_79.Def_WSubmissionThreeSumTernaryWantedCanonical
-- name    : WSubmissionThreeSumTernaryWantedCanonical
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-14T07:22:01.215938+00:00
-- url     : https://prove2.me/theorems/77794845-d3f5-56ed-8a36-f920d3a2baf3
-- title:
--   W module Submission.ThreeSum.TernaryWantedCanonical
-- statement:
--   Deterministic integer 3SUM in O(n^1.9202794081847461) word-RAM time: a single word-RAM program decides 3SUM on every instance, and for every kappa its running time is O(n^r) with r = 19202794081847461/10^16 on inputs of polynomial magnitude, for all sufficiently large word sizes. The internal threshold is 1920279408184742288378697551909589122/10^36, strictly below the stated rational. mvp593/math 3sum.
-- source:
--   mvp593/math 3sum/publish (Apache-2.0; Wang Jiong-han weighted cache, c0ldzy17/floration ternary construction, Wharton/Bojnal; benchmark Alman-Vassilevska Williams via Anthropic). Lean v4.33.1 native. Internal exponent 1920279408184742288378697551909589122/10^36; mission specialization at 19202794081847461/10^16 by norm_num.

import Definitions.hex_fb.hex_9c.Def_WSubmissionThreeSumTernaryWantedRadix
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

namespace ThreeSum.TernaryWantedCanonical
open TernaryWantedRadix

/-- Native blocks are consumed from least native position upward; canonical
word addresses append the corresponding word block in this same order. -/
def encode (digits : List ℕ) (R code : ℕ) : List ℕ → ℕ
  | [] => code
  | i::is => encode digits R (code*R+digits.getD i 0) is

def wantedCodes (p : ℤ) (raws : List ℤ) (digits : List ℕ) (j : ℕ)
    (x : ℤ) (code R : ℕ) : List ℕ :=
  (wantedOutputs p raws j x).map (encode digits R code)

@[simp] theorem wantedCodes_length (p : ℤ) (raws : List ℤ) (digits : List ℕ)
    (j : ℕ) (x : ℤ) (code R : ℕ) :
    (wantedCodes p raws digits j x code R).length=(wantedOutputs p raws j x).length := by
  simp [wantedCodes]

theorem wantedCodes_succ (p : ℤ) (raws : List ℤ) (digits : List ℕ)
    (j : ℕ) (x : ℤ) (code R : ℕ) :
    wantedCodes p raws digits (j+1) x code R = (localBucket p raws x).flatMap fun i =>
      wantedCodes p raws digits j ((x-raws.getD i 0)/p) (code*R+digits.getD i 0) R := by
  simp [wantedCodes,wantedOutputs,List.map_flatMap,List.map_map,Function.comp_def,encode]

def codeLimit (N code R j : ℕ) : ℕ := (code+R)*(2*(N+R))^j

theorem codeLimit_base {N code R j : ℕ} (hN : 1 ≤ N) :
    code+R ≤ codeLimit N code R j := by
  unfold codeLimit
  exact Nat.le_mul_of_pos_right _ (Nat.pow_pos (by omega))

theorem codeLimit_child {N code R j digit : ℕ} (hN : 1 ≤ N) (hdigit : digit < R) :
    codeLimit N (code*R+digit) R j ≤ codeLimit N code R (j+1) := by
  unfold codeLimit
  rw [pow_succ']
  have h : code*R+digit+R ≤ (code+R)*(2*(N+R)) := by nlinarith
  simpa only [Nat.mul_assoc] using Nat.mul_le_mul_right ((2*(N+R))^j) h

theorem wantedCodes_bound (p : ℤ) (raws : List ℤ) (digits : List ℕ) (R : ℕ)
    (hN : 1 ≤ raws.length) (hdigits : ∀ i < raws.length, digits.getD i 0 < R) :
    ∀ j x code z, z ∈ wantedCodes p raws digits j x code R →
      z ≤ codeLimit raws.length code R j := by
  intro j
  induction j with
  | zero => intro x code z hz; simp [wantedCodes,wantedOutputs,encode] at hz; subst z; simp [codeLimit]
  | succ j ih =>
    intro x code z hz
    rw [wantedCodes_succ] at hz
    obtain ⟨i,hi,hz⟩ := List.mem_flatMap.mp hz
    exact (ih _ _ _ hz).trans (codeLimit_child hN (hdigits i (mem_localBucket _ _ _ _ |>.mp hi).1))

end ThreeSum.TernaryWantedCanonical
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/


