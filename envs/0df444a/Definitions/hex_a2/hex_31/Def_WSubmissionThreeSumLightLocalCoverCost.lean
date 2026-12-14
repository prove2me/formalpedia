-- Prove2me | Definitions.hex_a2.hex_31.Def_WSubmissionThreeSumLightLocalCoverCost
-- name    : WSubmissionThreeSumLightLocalCoverCost
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-14T19:15:28.777896+00:00
-- url     : https://prove2.me/theorems/a2313b24-6e66-5c92-916a-805c22edfed3
-- title:
--   W module Submission.ThreeSum.LightLocalCoverCost
-- statement:
--   Deterministic integer 3SUM in O(n^1.9202794081847461) word-RAM time: a single word-RAM program decides 3SUM on every instance, and for every kappa its running time is O(n^r) with r = 19202794081847461/10^16 on inputs of polynomial magnitude, for all sufficiently large word sizes. The internal threshold is 1920279408184742288378697551909589122/10^36, strictly below the stated rational. mvp593/math 3sum.
-- source:
--   mvp593/math 3sum/publish (Apache-2.0; Wang Jiong-han weighted cache, c0ldzy17/floration ternary construction, Wharton/Bojnal; benchmark Alman-Vassilevska Williams via Anthropic). Lean v4.33.1 native. Internal exponent 1920279408184742288378697551909589122/10^36; mission specialization at 19202794081847461/10^16 by norm_num.

import Definitions.hex_83.hex_61.Def_WSubmissionThreeSumLightLocalCoverLayout
import Definitions.hex_2e.hex_c9.Def_WSubmissionThreeSumLocalParameterBounds
import Definitions.hex_6a.hex_7b.Def_WSubmissionThreeSumApspLangRegions
import Definitions.hex_ae.hex_c2.Def_WSubmissionThreeSumApspLangLibSqrt
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

/-! # Polynomial bounds for the actual local-cover procedures -/

namespace ThreeSum.LightLocalCoverCost

open Light LocalCoverBounds GlobalEncoding LightLocalCoverSchedule LightLocalCoverLayout

set_option maxHeartbeats 1500000

theorem hash_time_bound (L n p : ℕ) :
    LightHashHistogram.time L n p p ≤ 1000*(L+1)*(n+1)*(p+1) := by
  have hm := Nat.mul_le_mul_left n (Nat.log_le_self 2 (L*p+1))
  unfold LightHashHistogram.time LightMaskHashes.time LightOneHot.time
    LightResidues.residuesTime LightResidues.residueBudget LightHistogram.histogramTime
    LightHistogram.countTime powTableTime fillTime
  ring_nf at hm ⊢
  omega

theorem greedy_time_bound (N C T : ℕ) :
    LightCoverGreedy.time N C T ≤ 1000*(N+1)*(C+1)*(T+1) := by
  unfold LightCoverGreedy.time LightCoverGreedy.roundTime LightCoverSelect.time
    LightCoverScores.time LightBooleanDot.time LightMinimum.time LightCoverUpdate.time fillTime
  ring_nf
  omega

theorem mask_table_time_bound (L n : ℕ) :
    LightMaskBitTable.time L n ≤ 400*(n+1)*(L+1)^2 := by
  have hm := Nat.mul_le_mul_left n (LightMaskBits.time_bound L)
  have hs : n ≤ n*(L+1)^2 := Nat.le_mul_of_pos_right _ (by positivity)
  unfold LightMaskBitTable.time
  ring_nf at hm hs ⊢
  omega

theorem candidate_time_bound {L n p N B : ℕ}
    (hB : 1 ≤ B) (hL : L+1 ≤ B) (hn : n+1 ≤ B) (hp : p+1 ≤ B) (hN : N+1 ≤ B) :
    LightLocalCoverCandidate.time L n p N ≤ 5000*B^4 := by
  have hdecode : LightWeightDecode.time L N ≤ 600*B^2 := by
    calc
      _ ≤ 600*(L+1)*(N+1) := LightWeightDecode.time_bound L N
      _ ≤ 600*B*B := by gcongr
      _ = _ := by ring
  have hhash : LightHashHistogram.time L n p p ≤ 1000*B^3 := by
    calc
      _ ≤ 1000*(L+1)*(n+1)*(p+1) := hash_time_bound L n p
      _ ≤ 1000*B*B*B := by gcongr
      _ = _ := by ring
  have hn2 : n*n+1 ≤ B^2 := by
    have hm := Nat.pow_le_pow_left hn 2
    nlinarith
  have hp2 : p*p ≤ B^2 := by
    have hm := Nat.pow_le_pow_left hp 2
    nlinarith
  have hB2 : B ≤ B^2 := Nat.le_self_pow (by decide) B
  have hrest : L+n+p*p+1 ≤ 3*B^2 := by omega
  have hrow : LightLocalCoverRow.time L n p ≤ 1800*B^4 := by
    calc
      _ ≤ 600*(n*n+1)*(L+n+p*p+1) := LightLocalCoverRow.time_bound L n p
      _ ≤ 600*(B^2)*(3*B^2) := Nat.mul_le_mul (Nat.mul_le_mul_left 600 hn2) hrest
      _ = _ := by ring
  have hb24 := Nat.pow_le_pow_right hB (by decide : 2 ≤ 4)
  have hb34 := Nat.pow_le_pow_right hB (by decide : 3 ≤ 4)
  have hb4 : 1 ≤ B^4 := Nat.pow_pos (by omega)
  unfold LightLocalCoverCandidate.time
  omega

theorem matrix_time_bound {L n p N B : ℕ}
    (hB : 1 ≤ B) (hL : L+1 ≤ B) (hn : n+1 ≤ B) (hp : p+1 ≤ B) (hN : N+1 ≤ B) :
    LightLocalCoverMatrix.time L n p N ≤ 6000*B^5 := by
  have hc := candidate_time_bound hB hL hn hp hN
  have hm := Nat.mul_le_mul (show N ≤ B by omega) (Nat.add_le_add_right hc 200)
  have hb5 : B ≤ B^5 := Nat.le_self_pow (by decide) B
  have hb5' : 1 ≤ B^5 := Nat.pow_pos (by omega)
  unfold LightLocalCoverMatrix.time
  ring_nf at hm ⊢
  omega

theorem host_time_bound {h B : ℕ}
    (hB : 1 ≤ B) (hL : 512*h+1 ≤ B) (hn : vertices h+1 ≤ B)
    (hp : localPrime h+1 ≤ B) (hN : rows h+1 ≤ B) (hT : scheduleSize h+1 ≤ B) :
    LightLocalCoverHost.time h ≤ 8000*B^5 := by
  have hm := matrix_time_bound hB hL hn hp hN
  have hp2 : cols h+1 ≤ B^2 := by
    have hs := Nat.pow_le_pow_left hp 2
    unfold cols
    nlinarith
  have hg : LightCoverGreedy.time (rows h) (cols h) (scheduleSize h) ≤ 1000*B^4 := by
    calc
      _ ≤ 1000*(rows h+1)*(cols h+1)*(scheduleSize h+1) := greedy_time_bound _ _ _
      _ ≤ 1000*B*(B^2)*B := by gcongr
      _ = _ := by ring
  have hh : LightWeightGather.time (scheduleSize h) (2*(512*h)) ≤ 260*B^2 := by
    calc
      _ ≤ 130*(scheduleSize h+1)*(2*(512*h)+1) := LightWeightGather.time_bound _ _
      _ ≤ 130*B*(2*B) := Nat.mul_le_mul (Nat.mul_le_mul_left 130 hT) (by omega)
      _ = _ := by ring
  have hb25 := Nat.pow_le_pow_right hB (by decide : 2 ≤ 5)
  have hb45 := Nat.pow_le_pow_right hB (by decide : 4 ≤ 5)
  have hb5 : 1 ≤ B^5 := Nat.pow_pos (by omega)
  unfold LightLocalCoverHost.time
  change LightLocalCoverMatrix.time (512*h) (vertices h) (localPrime h) (rows h)+
    LightCoverGreedy.time (rows h) (cols h) (scheduleSize h)+
    LightWeightGather.time (scheduleSize h) (2*(512*h))+200 ≤ _
  omega

theorem build_time_bound {h B : ℕ}
    (hB : 1 ≤ B) (hL : 512*h+1 ≤ B) (hn : vertices h+1 ≤ B)
    (hp : localPrime h+1 ≤ B) (hN : rows h+1 ≤ B) (hT : scheduleSize h+1 ≤ B) :
    LightLocalCoverBuild.time h ≤ 10000*B^5 := by
  have hc := host_time_bound hB hL hn hp hN hT
  have he : LightSubsetEnumerationSetup.time (512*h) h ≤ 800*B^2 := by
    calc
      _ ≤ 800*(512*h+1)*((512*h).choose h+1) := LightSubsetEnumerationSetup.time_bound _ _
      _ ≤ 800*B*B := Nat.mul_le_mul (Nat.mul_le_mul_left 800 hL) hn
      _ = _ := by ring
  have hb : LightMaskBitTable.time (512*h) (vertices h) ≤ 400*B^3 := by
    calc
      _ ≤ 400*(vertices h+1)*(512*h+1)^2 := mask_table_time_bound _ _
      _ ≤ 400*B*(B^2) := by gcongr
      _ = _ := by ring
  have hb25 := Nat.pow_le_pow_right hB (by decide : 2 ≤ 5)
  have hb35 := Nat.pow_le_pow_right hB (by decide : 3 ≤ 5)
  have hb5 : 1 ≤ B^5 := Nat.pow_pos (by omega)
  unfold LightLocalCoverBuild.time
  change LightSubsetEnumerationSetup.time (512*h) h+
    LightMaskBitTable.time (512*h) (vertices h)+LightLocalCoverHost.time h+200 ≤ _
  omega

end ThreeSum.LightLocalCoverCost
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/


