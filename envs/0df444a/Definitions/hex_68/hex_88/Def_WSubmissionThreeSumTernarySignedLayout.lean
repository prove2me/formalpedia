-- Prove2me | Definitions.hex_68.hex_88.Def_WSubmissionThreeSumTernarySignedLayout
-- name    : WSubmissionThreeSumTernarySignedLayout
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-14T08:51:45.288973+00:00
-- url     : https://prove2.me/theorems/68885e97-1cb6-5d78-967a-18c73c557e22
-- title:
--   W module Submission.ThreeSum.TernarySignedLayout
-- statement:
--   Deterministic integer 3SUM in O(n^1.9202794081847461) word-RAM time: a single word-RAM program decides 3SUM on every instance, and for every kappa its running time is O(n^r) with r = 19202794081847461/10^16 on inputs of polynomial magnitude, for all sufficiently large word sizes. The internal threshold is 1920279408184742288378697551909589122/10^36, strictly below the stated rational. mvp593/math 3sum.
-- source:
--   mvp593/math 3sum/publish (Apache-2.0; Wang Jiong-han weighted cache, c0ldzy17/floration ternary construction, Wharton/Bojnal; benchmark Alman-Vassilevska Williams via Anthropic). Lean v4.33.1 native. Internal exponent 1920279408184742288378697551909589122/10^36; mission specialization at 19202794081847461/10^16 by norm_num.

import Definitions.hex_7a.hex_90.Def_WSubmissionThreeSumLightTernarySignedRow
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

/-! Explicit physical offsets for original digit coordinates and both tags. -/
namespace ThreeSum.TernarySignedLayout
open TernarySignedReduction

def offset (J i : ℕ) : ℕ := if i<J then J-1-i else i
def feature {J : ℕ} (f : Coordinate J→ℤ) (i : ℕ) : ℤ :=
  if h : i<J then f (.inl ⟨i,h⟩) else if i=J then f (.inr false) else f (.inr true)

theorem offset_lt {J i : ℕ} (hi : i<J+2) : offset J i<J+2 := by
  unfold offset
  split_ifs <;> omega

theorem offset_involutive {J i : ℕ} (hi : i<J+2) : offset J (offset J i)=i := by
  by_cases h : i<J
  · have hr : J-1-i<J := by omega
    simp only [offset,if_pos h,if_pos hr]
    omega
  · simp only [offset,if_neg h]

theorem row_logical_read {μ : ℕ→ℤ} {dst J : ℕ} {f : Coordinate J→ℤ}
    (hrow : LightTernarySignedRow.Row μ dst J f) {i : ℕ} (hi : i<J+2) :
    μ (dst+offset J i)=feature f i := by
  by_cases hd : i<J
  · have he : dst+(J-1-i)=dst+J-1-i := by omega
    simp only [offset,if_pos hd,feature,dif_pos hd,he]
    exact hrow.1 ⟨i,hd⟩
  · by_cases hz : i=J
    · subst i
      simpa [offset,feature] using hrow.2.1
    · have he : i=J+1 := by omega
      subst i
      simpa [offset,feature,Nat.add_assoc] using hrow.2.2

theorem row_physical_read {μ : ℕ→ℤ} {dst J : ℕ} {f : Coordinate J→ℤ}
    (hrow : LightTernarySignedRow.Row μ dst J f) {i : ℕ} (hi : i<J+2) :
    μ (dst+i)=feature f (offset J i) := by
  have h := row_logical_read hrow (offset_lt hi)
  rwa [offset_involutive hi] at h

theorem feature_abs {J U : ℕ} {f : Coordinate J→ℤ}
    (hf : ∀ k, |f k|≤(U : ℤ)) (i : ℕ) : |feature f i|≤(U : ℤ) := by
  unfold feature
  split_ifs <;> exact hf _

end ThreeSum.TernarySignedLayout
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/


