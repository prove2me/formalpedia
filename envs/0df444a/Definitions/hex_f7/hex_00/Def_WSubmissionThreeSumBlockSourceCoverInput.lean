-- Prove2me | Definitions.hex_f7.hex_00.Def_WSubmissionThreeSumBlockSourceCoverInput
-- name    : WSubmissionThreeSumBlockSourceCoverInput
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-14T17:05:17.960778+00:00
-- url     : https://prove2.me/theorems/f7009e41-7eb7-5f31-8273-14c08b716857
-- title:
--   W module Submission.ThreeSum.BlockSourceCoverInput
-- statement:
--   Deterministic integer 3SUM in O(n^1.9202794081847461) word-RAM time: a single word-RAM program decides 3SUM on every instance, and for every kappa its running time is O(n^r) with r = 19202794081847461/10^16 on inputs of polynomial magnitude, for all sufficiently large word sizes. The internal threshold is 1920279408184742288378697551909589122/10^36, strictly below the stated rational. mvp593/math 3sum.
-- source:
--   mvp593/math 3sum/publish (Apache-2.0; Wang Jiong-han weighted cache, c0ldzy17/floration ternary construction, Wharton/Bojnal; benchmark Alman-Vassilevska Williams via Anthropic). Lean v4.33.1 native. Internal exponent 1920279408184742288378697551909589122/10^36; mission specialization at 19202794081847461/10^16 by norm_num.

import Definitions.hex_44.hex_92.Def_WSubmissionThreeSumLightLocalCoverTables
import Definitions.hex_9b.hex_b1.Def_WSubmissionThreeSumBlockSourceFlags
import Definitions.hex_6a.hex_7b.Def_WSubmissionThreeSumApspLangRegions
import Definitions.hex_ba.hex_ac.Def_WSubmissionThreeSumApspLangTactics
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

/-!
# Constructed local-cover output as source-encoding input

This adapter connects the actual cover builder's retained candidate tables
and gathered occurrence rows to the exact reads used by source preparation.
Occurrence order, repeated candidates, and both independent bucket tables
are preserved without further searching or histogram construction.
-/

namespace ThreeSum.BlockSourceCoverInput

open Light GlobalEncoding LocalCoverBounds BlockCoefficientRows BlockSourceFlags

structure Input (μ : ℕ → ℤ) (h maps candidates histL histR : ℕ) : Prop where
  candidates : ∀ s : Occurrence h,
    μ (candidates+s.val) = (LightLocalCoverSchedule.candidateAt h s : ℤ)
  leftRows : ∀ s < scheduleSize h, ∀ t < 512*h,
    μ (maps+2*(512*h)*s+t) = (mapRow h false s t : ℤ)
  rightRows : ∀ s < scheduleSize h, ∀ t < 512*h,
    μ (maps+2*(512*h)*s+512*h+t) = (mapRow h true s t : ℤ)
  leftCounts : ∀ k < LightLocalCoverSchedule.rows h, ∀ r < localPrime h,
    μ (histL+k*localPrime h+r) = (leftCount h k r : ℤ)
  rightCounts : ∀ k < LightLocalCoverSchedule.rows h, ∀ r < localPrime h,
    μ (histR+k*localPrime h+r) = (rightCount h k r : ℤ)

theorem of_cover {μ : ℕ → ℤ} {h allMaps matrix maps candidates histL histR : ℕ}
    (H : LightLocalCoverTables.Data μ h allMaps histL histR matrix)
    (R : LightLocalCoverTables.ScheduleRows μ h maps)
    (I : ∀ s : Occurrence h,
      μ (candidates+s.val) = (LightLocalCoverSchedule.candidateAt h s : ℤ)) :
    Input μ h maps candidates histL histR := by
  refine ⟨I,?_,?_,?_,?_⟩
  · intro s hs t ht
    simpa only [Nat.mul_comm s (2*(512*h))] using (R s hs t ht).1
  · intro s hs t ht
    simpa only [Nat.mul_comm s (2*(512*h))] using (R s hs t ht).2
  · intro k hk r hr
    exact (H.counts_read hk hr).1
  · intro k hk r hr
    exact (H.counts_read hk hr).2

theorem Input.of_kept {μ ν : ℕ → ℤ} {h maps candidates histL histR bound : ℕ}
    (H : Input μ h maps candidates histL histR) (K : Kept μ ν bound)
    (hmaps : maps+2*(512*h)*scheduleSize h ≤ bound)
    (hcandidates : candidates+scheduleSize h ≤ bound)
    (hleft : histL+LightLocalCoverSchedule.rows h*localPrime h ≤ bound)
    (hright : histR+LightLocalCoverSchedule.rows h*localPrime h ≤ bound) :
    Input ν h maps candidates histL histR := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro s
    rw [K _ (by have hs := s.isLt; omega)]
    exact H.candidates s
  · intro s hs t ht
    have he := Nat.mul_le_mul_left (2*(512*h)) (show s+1 ≤ scheduleSize h by omega)
    simp only [Nat.mul_add,Nat.mul_one] at he
    rw [K _ (by omega)]
    exact H.leftRows s hs t ht
  · intro s hs t ht
    have he := Nat.mul_le_mul_left (2*(512*h)) (show s+1 ≤ scheduleSize h by omega)
    simp only [Nat.mul_add,Nat.mul_one] at he
    rw [K _ (by omega)]
    exact H.rightRows s hs t ht
  · intro k hk r hr
    have he := Nat.mul_le_mul_right (localPrime h) (show k+1 ≤ LightLocalCoverSchedule.rows h by omega)
    simp only [Nat.add_mul,Nat.one_mul] at he
    rw [K _ (by omega)]
    exact H.leftCounts k hk r hr
  · intro k hk r hr
    have he := Nat.mul_le_mul_right (localPrime h) (show k+1 ≤ LightLocalCoverSchedule.rows h by omega)
    simp only [Nat.add_mul,Nat.one_mul] at he
    rw [K _ (by omega)]
    exact H.rightCounts k hk r hr

end ThreeSum.BlockSourceCoverInput
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/


