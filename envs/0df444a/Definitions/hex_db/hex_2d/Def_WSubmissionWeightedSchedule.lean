-- Prove2me | Definitions.hex_db.hex_2d.Def_WSubmissionWeightedSchedule
-- name    : WSubmissionWeightedSchedule
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-14T12:31:53.618607+00:00
-- url     : https://prove2.me/theorems/db2dc3a4-4dea-5c69-8124-60efffd4bd09
-- title:
--   W module Submission.Weighted.Schedule
-- statement:
--   Deterministic integer 3SUM in O(n^1.9202794081847461) word-RAM time: a single word-RAM program decides 3SUM on every instance, and for every kappa its running time is O(n^r) with r = 19202794081847461/10^16 on inputs of polynomial magnitude, for all sufficiently large word sizes. The internal threshold is 1920279408184742288378697551909589122/10^36, strictly below the stated rational. mvp593/math 3sum.
-- source:
--   mvp593/math 3sum/publish (Apache-2.0; Wang Jiong-han weighted cache, c0ldzy17/floration ternary construction, Wharton/Bojnal; benchmark Alman-Vassilevska Williams via Anthropic). Lean v4.33.1 native. Internal exponent 1920279408184742288378697551909589122/10^36; mission specialization at 19202794081847461/10^16 by norm_num.

import Definitions.hex_43.hex_a7.Def_WSubmissionWeightedBankEnumeration
import Definitions.hex_b2.hex_99.Def_WSubmissionWeightedNearBankEnumeration
import Definitions.hex_c4.hex_f5.Def_WSubmissionThreeSumTernaryEuler
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

/-! Integral caller schedule. The cache score is distinct from ordinary degree.
These statements certify the actual natural cutoffs, including crossing slack.
-/
namespace ThreeSum.WeightedSchedule
open TernaryJointType WeightedBankEnumeration

def fixedLength (m : ℕ) : ℕ := 600000000000000000000*m
def fixedPi (m : ℕ) : DigitType :=
  ![487233544661782305594*m,95190656671361034048*m,17575798666856660358*m]
def fixedAlpha (m : ℕ) : DigitType :=
  ![540687472553081709404*m,53453927891299403810*m,5858599555618886786*m]
def sourceRank (m : ℕ) : ℕ := 65171127002537177382*m
def bankCut (m : ℕ) : ℕ := 208583773991487092479797000000000000000000000*m
def dropBudget (m : ℕ) : ℕ := 13761895979881286925828153757614465937841904*m
def treeBudget (m : ℕ) : ℕ := dropBudget m+3413539902549447179746663

theorem fixedPi_total (m : ℕ) : ∑ d : Fin 3, fixedPi m d = fixedLength m := by
  simp [Fin.sum_univ_three,fixedPi,fixedLength]; omega

theorem fixedAlpha_total (m : ℕ) : ∑ d : Fin 3, fixedAlpha m d = fixedLength m := by
  simp [Fin.sum_univ_three,fixedAlpha,fixedLength]; omega

theorem thirds (m : ℕ) : fixedPi m 2=3*fixedAlpha m 2 := by
  simp [fixedPi,fixedAlpha]; omega

theorem marginal_schedule (m : ℕ) :
    fixedAlpha m 0=fixedPi m 0+fixedPi m 1/2+fixedPi m 2/3 ∧
    fixedAlpha m 1=fixedPi m 1/2+fixedPi m 2/3 := by
  simp [fixedPi,fixedAlpha]; omega

theorem cacheCost_counts {N : ℕ} (Q : TritWord N) :
    cacheCost Q=1705524319087108937388754*digitCount Q 1+3413539902549447179746664*digitCount Q 2 := by
  unfold cacheCost WeightedCache.cost digitCount
  rw [Finset.mul_sum,Finset.mul_sum,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  generalize Q i=d
  fin_cases d <;> norm_num <;> decide

theorem rank_counts {N : ℕ} (Q : TritWord N) :
    TernaryBank.rank Q=digitCount Q 1+2*digitCount Q 2 := by
  unfold TernaryBank.rank digitCount
  rw [Finset.mul_sum,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  generalize Q i=d
  fin_cases d <;> norm_num <;> decide

theorem same_type_cost {N : ℕ} {Q R : TritWord N} {π : DigitType}
    (hQ : HasType Q π) (hR : HasType R π) : cacheCost Q=cacheCost R := by
  rw [cacheCost_counts,cacheCost_counts,hQ 1,hQ 2,hR 1,hR 2]

theorem source_rank {m : ℕ} {A : TritWord (fixedLength m)}
    (hA : HasType A (fixedAlpha m)) : TernaryBank.rank A=sourceRank m := by
  rw [rank_counts,hA 1,hA 2]
  simp [fixedAlpha,sourceRank]; omega

theorem output_rank {m : ℕ} {Q : TritWord (fixedLength m)}
    (hQ : HasType Q (fixedPi m)) : TernaryBank.rank Q=2*sourceRank m := by
  rw [rank_counts,hQ 1,hQ 2]
  simp [fixedPi,sourceRank]; omega

theorem output_cost {m : ℕ} {Q : TritWord (fixedLength m)}
    (hQ : HasType Q (fixedPi m)) : cacheCost Q=bankCut m+dropBudget m := by
  rw [cacheCost_counts,hQ 1,hQ 2]
  simp [fixedPi,bankCut,dropBudget]; omega

theorem query_outside {m : ℕ} {Q : TritWord (fixedLength m)}
    (hm : 0<m) (hQ : HasType Q (fixedPi m)) : bankCut m<cacheCost Q := by
  rw [output_cost hQ]; unfold dropBudget; omega

theorem query_boundary {m : ℕ} {Q : TritWord (fixedLength m)}
    (hQ : HasType Q (fixedPi m)) : cacheCost Q+3413539902549447179746663-bankCut m=treeBudget m := by
  rw [output_cost hQ]; unfold treeBudget; omega

theorem base_layer_covered (m : ℕ) : 3413539902549447179746664*sourceRank m≤2*bankCut m := by
  unfold sourceRank bankCut; omega

theorem source_rank_bounded (m : ℕ) : sourceRank m≤2*fixedLength m := by
  unfold sourceRank fixedLength; omega

end ThreeSum.WeightedSchedule
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/


