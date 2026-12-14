-- Prove2me | Definitions.hex_b9.hex_3e.Def_WSubmissionThreeSumLightLocalCoverRetention
-- name    : WSubmissionThreeSumLightLocalCoverRetention
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-14T16:28:15.728161+00:00
-- url     : https://prove2.me/theorems/b93efde7-087b-5eb6-bf74-839052cf45f9
-- title:
--   W module Submission.ThreeSum.LightLocalCoverRetention
-- statement:
--   Deterministic integer 3SUM in O(n^1.9202794081847461) word-RAM time: a single word-RAM program decides 3SUM on every instance, and for every kappa its running time is O(n^r) with r = 19202794081847461/10^16 on inputs of polynomial magnitude, for all sufficiently large word sizes. The internal threshold is 1920279408184742288378697551909589122/10^36, strictly below the stated rational. mvp593/math 3sum.
-- source:
--   mvp593/math 3sum/publish (Apache-2.0; Wang Jiong-han weighted cache, c0ldzy17/floration ternary construction, Wharton/Bojnal; benchmark Alman-Vassilevska Williams via Anthropic). Lean v4.33.1 native. Internal exponent 1920279408184742288378697551909589122/10^36; mission specialization at 19202794081847461/10^16 by norm_num.

import Definitions.hex_e8.hex_f8.Def_WSubmissionThreeSumLightLocalCoverInit
import Definitions.hex_e5.hex_c1.Def_WSubmissionThreeSumApspLangLibCopy
import Definitions.hex_8d.hex_b2.Def_WSubmissionThreeSumApspLangLibSeg
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

/-! # Retained local-cover tables survive reuse of the returned free region -/

namespace ThreeSum.LightLocalCoverRetention

open Light LocalCoverBounds GlobalEncoding LightLocalCoverSchedule LightLocalCoverTables
open LightLocalCoverLayout LightLocalCoverMetadata

set_option maxHeartbeats 1000000

theorem base_le_nextFree (base h : ℕ) : base ≤ nextFree base h := by
  unfold nextFree scheduleMaps work matrixPtr hist1 hist0 raw1 raw0 maps bitPtr
    LightCoverGreedy.total
  omega

theorem table_ends_le (base h : ℕ) :
    maps base h+rows h*(2*(512*h)) ≤ nextFree base h ∧
    hist0 base h+rows h*localPrime h ≤ nextFree base h ∧
    hist1 base h+rows h*localPrime h ≤ nextFree base h ∧
    matrixPtr base h+rows h*cols h ≤ nextFree base h ∧
    candidates base h+scheduleSize h ≤ nextFree base h := by
  unfold nextFree scheduleMaps candidates work matrixPtr hist1 hist0 raw1 raw0 maps bitPtr
    LightCoverGreedy.total LightCoverGreedy.out
  omega

theorem data_of_kept {μ ν : ℕ → ℤ} {base h : ℕ}
    (H : Data μ h (maps base h) (hist0 base h) (hist1 base h) (matrixPtr base h))
    (K : Kept μ ν (nextFree base h)) :
    Data ν h (maps base h) (hist0 base h) (hist1 base h) (matrixPtr base h) := by
  obtain ⟨hm,hl,hr,hx,_⟩ := table_ends_le base h
  exact H.of_kept K hm hl hr hx

theorem rows_of_kept {μ ν : ℕ → ℤ} {base h : ℕ}
    (H : ScheduleRows μ h (scheduleMaps base h))
    (K : Kept μ ν (nextFree base h)) :
    ScheduleRows ν h (scheduleMaps base h) := by
  intro s hs i hi
  have hm := Nat.mul_le_mul_right (2*(512*h)) (show s+1 ≤ scheduleSize h by omega)
  simp only [Nat.add_mul,one_mul] at hm
  rw [K _ (by unfold nextFree; omega),K _ (by unfold nextFree; omega)]
  exact H s hs i hi

theorem indices_of_kept {μ ν : ℕ → ℤ} {base h : ℕ}
    (H : ∀ s : Occurrence h, μ (candidates base h+s.val) = (candidateAt h s : ℤ))
    (K : Kept μ ν (nextFree base h)) :
    ∀ s : Occurrence h, ν (candidates base h+s.val) = (candidateAt h s : ℤ) := by
  intro s
  have he := (table_ends_le base h).2.2.2.2
  rw [K _ (by have hs := s.isLt; omega)]
  exact H s

theorem header_of_kept {μ ν : ℕ → ℤ} {free h : ℕ}
    (H : Seg μ free (LightLocalCoverInit.values free h))
    (K : Kept μ ν (nextFree (LightLocalCoverInit.base free) h)) :
    Seg ν free (LightLocalCoverInit.values free h) := by
  have he : free+20 ≤ nextFree (LightLocalCoverInit.base free) h :=
    base_le_nextFree (LightLocalCoverInit.base free) h
  apply H.congr
  intro i hi
  have hi' : i < 20 := by
    simpa [LightLocalCoverInit.values,LightLocalParameters.values,LightLocalCounts.values,values] using hi
  exact K _ (by omega)

theorem nextFree_le_space (base h : ℕ) : nextFree base h ≤ space base h :=
  schedule_end_le_space base h

end ThreeSum.LightLocalCoverRetention
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/


