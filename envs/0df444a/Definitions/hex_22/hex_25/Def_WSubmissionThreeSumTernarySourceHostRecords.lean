-- Prove2me | Definitions.hex_22.hex_25.Def_WSubmissionThreeSumTernarySourceHostRecords
-- name    : WSubmissionThreeSumTernarySourceHostRecords
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-14T08:09:15.999414+00:00
-- url     : https://prove2.me/theorems/222591d9-3615-563d-96a6-f712f82a4aca
-- title:
--   W module Submission.ThreeSum.TernarySourceHostRecords
-- statement:
--   Deterministic integer 3SUM in O(n^1.9202794081847461) word-RAM time: a single word-RAM program decides 3SUM on every instance, and for every kappa its running time is O(n^r) with r = 19202794081847461/10^16 on inputs of polynomial magnitude, for all sufficiently large word sizes. The internal threshold is 1920279408184742288378697551909589122/10^36, strictly below the stated rational. mvp593/math 3sum.
-- source:
--   mvp593/math 3sum/publish (Apache-2.0; Wang Jiong-han weighted cache, c0ldzy17/floration ternary construction, Wharton/Bojnal; benchmark Alman-Vassilevska Williams via Anthropic). Lean v4.33.1 native. Internal exponent 1920279408184742288378697551909589122/10^36; mission specialization at 19202794081847461/10^16 by norm_num.

import Definitions.hex_43.hex_bd.Def_WSubmissionThreeSumWantedPairs
import Definitions.hex_6a.hex_7b.Def_WSubmissionThreeSumApspLangRegions
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
namespace ThreeSum.TernarySourceHostRecords
open Light

theorem cells_left (ps : List (ℕ × ℕ)) : ∀ i,
    (WantedPairs.cells ps).getD (2*i) 0=((ps.getD i (0,0)).1 : ℤ) := by
  induction ps with
  | nil => intro i; simp [WantedPairs.cells]
  | cons p ps ih =>
    intro i
    cases i with
    | zero => simp [WantedPairs.cells]
    | succ i => simpa [WantedPairs.cells,Nat.mul_succ,List.getD] using ih i

theorem cells_right (ps : List (ℕ × ℕ)) : ∀ i<ps.length,
    (WantedPairs.cells ps).getD (2*i+1) 0=((ps.getD i (0,0)).2 : ℤ) := by
  induction ps with
  | nil => intro i hi; simp at hi
  | cons p ps ih =>
    intro i hi
    cases i with
    | zero => simp [WantedPairs.cells]
    | succ i => simpa [WantedPairs.cells,Nat.mul_succ,List.getD,Nat.add_assoc] using ih i (by simpa using hi)

theorem pair_reads (ps : List (ℕ × ℕ)) (μ : ℕ → ℤ) (base : ℕ)
    (hseg : Seg μ base (WantedPairs.cells ps)) (i : ℕ) (hi : i<ps.length) :
    μ (base+2*i)=((ps.getD i (0,0)).1 : ℤ) ∧
      μ (base+2*i+1)=((ps.getD i (0,0)).2 : ℤ) := by
  have h0 : 2*i<(WantedPairs.cells ps).length := by rw [WantedPairs.cells_length]; omega
  have h1 : 2*i+1<(WantedPairs.cells ps).length := by rw [WantedPairs.cells_length]; omega
  constructor
  · exact (hseg _ h0).trans (by simpa only [List.getD_eq_getElem _ _ h0] using cells_left ps i)
  · have h := (hseg _ h1).trans (by simpa only [List.getD_eq_getElem _ _ h1] using cells_right ps i hi)
    simpa only [Nat.add_assoc] using h
end ThreeSum.TernarySourceHostRecords
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/


