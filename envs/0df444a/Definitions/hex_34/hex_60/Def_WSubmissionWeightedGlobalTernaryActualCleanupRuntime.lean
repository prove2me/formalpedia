-- Prove2me | Definitions.hex_34.hex_60.Def_WSubmissionWeightedGlobalTernaryActualCleanupRuntime
-- name    : WSubmissionWeightedGlobalTernaryActualCleanupRuntime
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-14T20:18:49.616052+00:00
-- url     : https://prove2.me/theorems/3460d561-a81b-54d1-aea9-63997ed12494
-- title:
--   W module Submission.Weighted.Global.TernaryActualCleanupRuntime
-- statement:
--   Deterministic integer 3SUM in O(n^1.9202794081847461) word-RAM time: a single word-RAM program decides 3SUM on every instance, and for every kappa its running time is O(n^r) with r = 19202794081847461/10^16 on inputs of polynomial magnitude, for all sufficiently large word sizes. The internal threshold is 1920279408184742288378697551909589122/10^36, strictly below the stated rational. mvp593/math 3sum.
-- source:
--   mvp593/math 3sum/publish (Apache-2.0; Wang Jiong-han weighted cache, c0ldzy17/floration ternary construction, Wharton/Bojnal; benchmark Alman-Vassilevska Williams via Anthropic). Lean v4.33.1 native. Internal exponent 1920279408184742288378697551909589122/10^36; mission specialization at 19202794081847461/10^16 by norm_num.

import Definitions.hex_1e.hex_ae.Def_WSubmissionWeightedGlobalBank
import Definitions.hex_b0.hex_d0.Def_WSubmissionWeightedGlobalLightTernaryPreparedPostSelection
import Definitions.hex_fb.hex_56.Def_WSubmissionWeightedGlobalCountFrontendBudget
import Definitions.hex_6a.hex_7b.Def_WSubmissionThreeSumApspLangRegions
import Definitions.hex_ba.hex_ac.Def_WSubmissionThreeSumApspLangTactics
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
/-
Adapted from proof-factory/3sum-bound, commit
8af82141280754b0c46d3dacb926426265da6f99. Apache-2.0.
Global caller migration for weighted caches and the new rational type.
This source is a proof obligation until it has passed Lean checking.
-/

noncomputable section
namespace ThreeSum.WeightedGlobalActualCleanupRuntime
open Light WeightedGlobalLocalParameters
set_option maxHeartbeats 6000000

def collisions (keys : ℕ→ℕ) (n : ℕ) : ℕ :=
  (TernaryOriginalCollisions.collisionPairs (fun i : Fin n=>keys i.val)).card

theorem stage_bound (keys : ℕ→ℕ) (size scan L n : ℕ) (hs : size≤n) (hscan : scan≤n) :
    LightOriginalSurvivorStage.time keys size scan L≤
      280*n+720+collisions keys size*(n*(120*L+330)+300) := by
  have hbad:=LightOriginalCollisionCleanup.bad_length_le_collisions keys size
  have hsurv:=(LightOriginalSurvivors.length_le keys size).trans hs
  have hcost : scan*(120*L+330)+300≤n*(120*L+330)+300 :=
    Nat.add_le_add_right (Nat.mul_le_mul_right _ hscan) _
  have hm:=Nat.mul_le_mul hbad hcost
  unfold LightOriginalSurvivorStage.time LightOriginalCollisionCleanup.time
    LightOriginalBucketFilter.time LightDeletedTwoSum.time LightColoredTwoSum.time
    LightBandLookup.time LightBandLookup.searchTime LightReportingGather.time
  change _≤280*n+720+collisions keys size*(n*(120*L+330)+300)
  change (LightOriginalCollisionCleanup.badIndices keys size).length*
    (scan*(120*L+330)+300)≤collisions keys size*(n*(120*L+330)+300) at hm
  nlinarith only [hm,hs,hsurv]

/-- Literal post-selection preparation, both exact collision cleanup passes,
and both compactions. The reporter's actual cost remains an explicit term. -/
theorem prepared_nat {N : ℕ} (S : WeightedSourceCountExecutionFactory.Setup N) (H : ℕ)
    (c : LightOriginalSurvivorPair.Layout) (keysB keysC : ℕ→ℕ) (n : ℕ)
    (hA : c.nA≤n) (hB : c.nB≤n) (hC : c.nC≤n) :
    LightWeightedGlobalPreparedPostSelection.time S H c keysB keysC+673≤
      LightWeightedGlobalMomentReporter.time S H+
        10000*(c.L+1)*(n+c.q+1+(collisions keysB c.nB+collisions keysC c.nC)*(n+1)) := by
  have hsb:=stage_bound keysB c.nB c.nA c.L n hB hA
  have hsc:=stage_bound keysC c.nC c.nA c.L n hC hA
  have hbase : 708*n+26*c.q+17*c.L+3972≤5000*(c.L+1)*(n+c.q+1) := by
    nlinarith [Nat.zero_le (c.L*n),Nat.zero_le (c.L*c.q)]
  have hinner : n*(120*c.L+330)+300≤1000*(c.L+1)*(n+1) := by
    nlinarith [Nat.zero_le (c.L*n)]
  have hbad:=Nat.mul_le_mul_left (collisions keysB c.nB+collisions keysC c.nC) hinner
  have hall : LightWeightedGlobalPreparedPostSelection.time S H c keysB keysC+673≤
      LightWeightedGlobalMomentReporter.time S H+708*n+26*c.q+17*c.L+3972+
        (collisions keysB c.nB+collisions keysC c.nC)*(n*(120*c.L+330)+300) := by
    unfold LightWeightedGlobalPreparedPostSelection.time LightTernaryFinalPreparation.time
      LightWeightedGlobalPostSelection.time LightOriginalSurvivorPair.time LightWeightedGlobalCompactReporter.time
    rw [LightOriginalCollisionScore.time_eq,LightOriginalCollisionScore.time_eq]
    unfold powTableTime
    nlinarith only [hsb,hsc,hB,hC]
  apply hall.trans
  have hrem :
      5000*(c.L+1)*(n+c.q+1)+
        (collisions keysB c.nB+collisions keysC c.nC)*(1000*(c.L+1)*(n+1))≤
      10000*(c.L+1)*(n+c.q+1+(collisions keysB c.nB+collisions keysC c.nC)*(n+1)) := by
    nlinarith [Nat.zero_le ((c.L+1)*(n+c.q+1)),
      Nat.zero_le ((c.L+1)*(collisions keysB c.nB+collisions keysC c.nC)*(n+1))]
  nlinarith only [hbase,hbad,hrem]

/-- The real executed cleanup and preparation fit below the frontend
exponent, using both actual original collision-cardinality bounds. -/
theorem prepared_post_bound {N : ℕ} (S : WeightedSourceCountExecutionFactory.Setup N) (H : ℕ)
    (c : LightOriginalSurvivorPair.Layout) (keysB keysC : ℕ→ℕ) (m J n : ℕ) (V : ℝ)
    (hn : 1<n) (hV : 0≤V)
    (hA : c.nA≤n) (hB : c.nB≤n) (hC : c.nC≤n)
    (hq : (c.q : ℝ)≤V*(n : ℝ)^WeightedGlobalCountFrontendBudget.frontendExponent)
    (hL : c.L≤2*fixedLength m*J)
    (hcolB : (collisions keysB c.nB : ℝ)≤(n : ℝ)^(7483/10000 : ℝ))
    (hcolC : (collisions keysC c.nC : ℝ)≤(n : ℝ)^(7483/10000 : ℝ)) :
    (LightWeightedGlobalPreparedPostSelection.time S H c keysB keysC+673 : ℕ)≤
      (LightWeightedGlobalMomentReporter.time S H : ℝ)+
        (1000000*(fixedLength m+1) : ℕ)*(J+1:ℕ)*(V+1)*
          (n : ℝ)^WeightedGlobalCountFrontendBudget.frontendExponent := by
  have hnR : (1 : ℝ)≤n := by exact_mod_cast hn.le
  have hn0 : (0 : ℝ)<n := by positivity
  let P:=(n : ℝ)^WeightedGlobalCountFrontendBudget.frontendExponent
  let R:=(n : ℝ)^(7483/10000 : ℝ)
  have hP : (n : ℝ)≤P := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hnR
      (show (1 : ℝ)≤WeightedGlobalCountFrontendBudget.frontendExponent by norm_num [WeightedGlobalCountFrontendBudget.frontendExponent])
  have hP1 : 1≤P := hnR.trans hP
  have hR0 : 0≤R := by positivity
  have hprod : (n : ℝ)*R≤P := by
    calc
      _=(n : ℝ)^(1+(7483/10000 : ℝ)) := by rw [Real.rpow_add hn0,Real.rpow_one]
      _≤_ := Real.rpow_le_rpow_of_exponent_le hnR (by norm_num [WeightedGlobalCountFrontendBudget.frontendExponent])
  have hcol : (collisions keysB c.nB+collisions keysC c.nC : ℕ)*(n+1:ℕ)≤4*P := by
    have hc : (collisions keysB c.nB+collisions keysC c.nC : ℕ)≤2*R := by
      push_cast
      dsimp only [R] at *
      linarith
    have hh := mul_le_mul hc (show ((n+1:ℕ):ℝ)≤2*n by push_cast;linarith) (by positivity) (by positivity)
    nlinarith only [hh,hprod]
  have hsize : (n+c.q+1+(collisions keysB c.nB+collisions keysC c.nC)*(n+1) : ℕ)≤6*(V+1)*P := by
    push_cast
    push_cast at hcol
    have hVP : 0≤V*P := mul_nonneg hV (by positivity)
    nlinarith only [hP,hP1,hq,hcol,hVP]
  have hL' : ((c.L+1 : ℕ):ℝ)≤((2*fixedLength m+1 : ℕ):ℝ)*(J+1 : ℕ) := by
    exact_mod_cast (show c.L+1≤(2*fixedLength m+1)*(J+1) by nlinarith)
  have hraw : (LightWeightedGlobalPreparedPostSelection.time S H c keysB keysC+673 : ℕ)≤
      (LightWeightedGlobalMomentReporter.time S H : ℝ)+
        10000*(c.L+1:ℕ)*(n+c.q+1+(collisions keysB c.nB+collisions keysC c.nC)*(n+1):ℕ) := by
    exact_mod_cast prepared_nat S H c keysB keysC n hA hB hC
  have hh:=mul_le_mul hL' hsize (by positivity) (by positivity)
  have hcoef : (10000 : ℝ)*(2*fixedLength m+1)*6≤1000000*(fixedLength m+1) := by
    have hlen : (0 : ℝ)≤(fixedLength m : ℝ) := by positivity
    nlinarith only [hlen]
  have hpos : 0≤((J+1:ℕ):ℝ)*(V+1)*P := by positivity
  have hfinal:=mul_le_mul_of_nonneg_right hcoef hpos
  dsimp only [P] at *
  push_cast at hraw hfinal hh ⊢
  nlinarith only [hraw,hh,hfinal]

end ThreeSum.WeightedGlobalActualCleanupRuntime
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/


