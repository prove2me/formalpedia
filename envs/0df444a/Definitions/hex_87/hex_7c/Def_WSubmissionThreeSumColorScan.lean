-- Prove2me | Definitions.hex_87.hex_7c.Def_WSubmissionThreeSumColorScan
-- name    : WSubmissionThreeSumColorScan
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-14T15:10:57.811368+00:00
-- url     : https://prove2.me/theorems/877c6132-fa28-513d-85e0-6b25d4a878b3
-- title:
--   W module Submission.ThreeSum.ColorScan
-- statement:
--   Deterministic integer 3SUM in O(n^1.9202794081847461) word-RAM time: a single word-RAM program decides 3SUM on every instance, and for every kappa its running time is O(n^r) with r = 19202794081847461/10^16 on inputs of polynomial magnitude, for all sufficiently large word sizes. The internal threshold is 1920279408184742288378697551909589122/10^36, strictly below the stated rational. mvp593/math 3sum.
-- source:
--   mvp593/math 3sum/publish (Apache-2.0; Wang Jiong-han weighted cache, c0ldzy17/floration ternary construction, Wharton/Bojnal; benchmark Alman-Vassilevska Williams via Anthropic). Lean v4.33.1 native. Internal exponent 1920279408184742288378697551909589122/10^36; mission specialization at 19202794081847461/10^16 by norm_num.

import Definitions.hex_8d.hex_aa.Def_WSubmissionThreeSumColorParameters
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

/-! # Correctness of a prefix of the literal coloring family -/

namespace ThreeSum.ColorScan

open ColorParameters

def Hit {n : ℕ} (x : Fin n → ℤ) (W t : ℕ) : Prop :=
  ∃ i, ∃ hi : i < count W, i < t ∧ ColorClassLists.witness (parameter hi) x

theorem hit_zero {n W : ℕ} (x : Fin n → ℤ) : ¬ Hit x W 0 := by
  rintro ⟨i,hi,hlt,_⟩
  omega

theorem hit_mono {n W a b : ℕ} {x : Fin n → ℤ} (hab : a ≤ b) :
    Hit x W a → Hit x W b := by
  rintro ⟨i,hi,hlt,hx⟩
  exact ⟨i,hi,hlt.trans_le hab,hx⟩

theorem hit_succ {n W t : ℕ} (x : Fin n → ℤ) (ht : t < count W) :
    Hit x W (t+1) ↔ Hit x W t ∨ ColorClassLists.witness (parameter ht) x := by
  constructor
  · rintro ⟨i,hi,hlt,hx⟩
    by_cases he : i=t
    · subst i
      exact Or.inr hx
    · exact Or.inl ⟨i,hi,by omega,hx⟩
  · rintro (⟨i,hi,hlt,hx⟩ | hx)
    · exact ⟨i,hi,by omega,hx⟩
    · exact ⟨t,ht,by omega,hx⟩

theorem hit_complete {n W : ℕ} (x : Fin n → ℤ) (hn : n ≤ 2^W) :
    Hit x W (count W) ↔ Coloring.DistinctZeroSum x := by
  rw [ColorParameters.reduction_correct x hn]
  constructor
  · rintro ⟨i,hi,_,hx⟩
    exact ⟨i,hi,hx⟩
  · rintro ⟨i,hi,hx⟩
    exact ⟨i,hi,hi,hx⟩

end ThreeSum.ColorScan
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/


