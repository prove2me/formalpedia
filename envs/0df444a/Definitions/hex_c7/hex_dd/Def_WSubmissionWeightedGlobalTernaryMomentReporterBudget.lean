-- Prove2me | Definitions.hex_c7.hex_dd.Def_WSubmissionWeightedGlobalTernaryMomentReporterBudget
-- name    : WSubmissionWeightedGlobalTernaryMomentReporterBudget
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-14T19:35:24.92057+00:00
-- url     : https://prove2.me/theorems/c7ddfa6f-f81a-55f9-a3de-b5ac21e2602e
-- title:
--   W module Submission.Weighted.Global.TernaryMomentReporterBudget
-- statement:
--   Deterministic integer 3SUM in O(n^1.9202794081847461) word-RAM time: a single word-RAM program decides 3SUM on every instance, and for every kappa its running time is O(n^r) with r = 19202794081847461/10^16 on inputs of polynomial magnitude, for all sufficiently large word sizes. The internal threshold is 1920279408184742288378697551909589122/10^36, strictly below the stated rational. mvp593/math 3sum.
-- source:
--   mvp593/math 3sum/publish (Apache-2.0; Wang Jiong-han weighted cache, c0ldzy17/floration ternary construction, Wharton/Bojnal; benchmark Alman-Vassilevska Williams via Anthropic). Lean v4.33.1 native. Internal exponent 1920279408184742288378697551909589122/10^36; mission specialization at 19202794081847461/10^16 by norm_num.

import Definitions.hex_1e.hex_ae.Def_WSubmissionWeightedGlobalBank
import Definitions.hex_36.hex_10.Def_WSubmissionWeightedGlobalLightTernaryMomentReporter
import Definitions.hex_6a.hex_7b.Def_WSubmissionThreeSumApspLangRegions
import Definitions.hex_ba.hex_ac.Def_WSubmissionThreeSumApspLangTactics
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
/-
Adapted from proof-factory/3sum-bound, commit
8af82141280754b0c46d3dacb926426265da6f99. Apache-2.0.
Global caller migration for weighted caches and the new rational type.
This source is a proof obligation until it has passed Lean checking.
-/

/-! The literal reporting program adds only a fixed-degree multiplicative
constant to the actual source/count host and its physical input/output sizes. -/
noncomputable section
namespace ThreeSum.WeightedGlobalMomentReporterBudget
open Light TernaryMomentSchedule TernaryWeightChannels

def circuitCost (c : ℕ×ℕ) : ℕ :=
  ((leftMoment c.1 c.2).compile LightTernaryScalarChannel.atoms).cost+
  ((rightMoment c.1 c.2).compile LightTernaryScalarChannel.atoms).cost+1000

def weightBudget (terms : ℕ) : ℕ :=
  (channels terms).foldr (fun c n => max (circuitCost c) n) 1000

theorem fold_floor (xs : List (ℕ×ℕ)) :
    1000≤xs.foldr (fun c n => max (circuitCost c) n) 1000 := by
  induction xs with
  | nil => rfl
  | cons c cs ih => exact ih.trans (Nat.le_max_right _ _)

theorem fold_member (xs : List (ℕ×ℕ)) (c : ℕ×ℕ) (hc : c∈xs) :
    circuitCost c≤xs.foldr (fun c n => max (circuitCost c) n) 1000 := by
  induction xs with
  | nil => simp at hc
  | cons e es ih =>
    rcases List.mem_cons.mp hc with rfl|hc
    · exact Nat.le_max_left _ _
    · exact (ih hc).trans (Nat.le_max_right _ _)

def base {N : ℕ} (S : WeightedSourceCountExecutionFactory.Setup N) : ℕ :=
  S.left.NL+S.right.NL+S.front.count+S.runtime+1

theorem cost_bound {N : ℕ} (S : WeightedSourceCountExecutionFactory.Setup N)
    (terms : ℕ) (c : ℕ×ℕ) (hc : c∈channels terms) :
    LightWeightedGlobalCertifiedMomentDriver.cost S c≤weightBudget terms*base S := by
  have hC : 1000≤weightBudget terms := fold_floor _
  have hcC : circuitCost c≤weightBudget terms := fold_member _ c hc
  have hL : ((leftMoment c.1 c.2).compile LightTernaryScalarChannel.atoms).cost+12≤weightBudget terms := by
    unfold circuitCost at hcC
    omega
  have hR : ((rightMoment c.1 c.2).compile LightTernaryScalarChannel.atoms).cost+12≤weightBudget terms := by
    unfold circuitCost at hcC
    omega
  have hl := Nat.mul_le_mul_left S.left.NL hL
  have hr := Nat.mul_le_mul_left S.right.NL hR
  have hq := Nat.mul_le_mul_right S.front.count (show 24≤weightBudget terms by omega)
  have ht := Nat.mul_le_mul_right S.runtime (show 1≤weightBudget terms by omega)
  unfold LightWeightedGlobalCertifiedMomentDriver.cost LightTernaryMomentChannelStep.time
    LightTernaryScalarChannel.time LightTernaryMomentAccumulate.time base
  nlinarith only [hl,hr,hq,ht,hC]

def driverConstant (terms : ℕ) : ℕ :=
  terms^2*(weightBudget terms+117)+13*terms+106

theorem driver_time_bound {N : ℕ} (S : WeightedSourceCountExecutionFactory.Setup N) (terms : ℕ) :
    LightWeightedGlobalCertifiedMomentDriver.time S terms≤driverConstant terms*base S := by
  let steps := channels terms
  have hB : 1≤base S := by unfold base; omega
  have hcount : S.front.count≤base S := by unfold base; omega
  have hc : ∀ c∈LightWeightedGlobalMomentDriver.labels steps,
      LightWeightedGlobalCertifiedMomentDriver.cost S (steps.getD c.1 (0,0))≤weightBudget terms*base S := by
    intro c hc
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hc
    have hi' : i<steps.length := List.mem_range.mp hi
    apply cost_bound S terms
    rw [List.getD_eq_getElem _ _ hi']
    exact List.getElem_mem hi'
  have ht := LightTernaryFixedChannelLoop.time_le_length
    (LightWeightedGlobalMomentDriver.labels steps) 115 (weightBudget terms*base S)
    (fun c => LightWeightedGlobalCertifiedMomentDriver.cost S (steps.getD c.1 (0,0))) hc
  simp only [LightWeightedGlobalMomentDriver.labels,List.length_map,List.length_range] at ht
  have hn := length_le terms
  have ha : 117+weightBudget terms*base S≤(weightBudget terms+117)*base S := by nlinarith
  have hmul := Nat.mul_le_mul_left steps.length ha
  have hnum := Nat.mul_le_mul_right ((weightBudget terms+117)*base S) hn
  have hrow := Nat.mul_le_mul_left (13*terms) hcount
  have hconst := Nat.mul_le_mul_left 106 hB
  unfold LightWeightedGlobalCertifiedMomentDriver.time LightWeightedGlobalMomentDriver.time
  rw [LightWeightedGlobalMomentChannelFactory.backend_length]
  simp only [Nat.reduceAdd,fillTime]
  unfold driverConstant LightWeightedGlobalMomentDriver.labels
  dsimp only [steps] at ht hmul
  nlinarith only [ht,hmul,hnum,hrow,hconst]

def reporterConstant (H : ℕ) : ℕ :=
  driverConstant (2*H+1)+LightTernaryMomentRow.time H+500

theorem reporter_time_bound {N : ℕ} (S : WeightedSourceCountExecutionFactory.Setup N) (H : ℕ) :
    LightWeightedGlobalMomentReporter.time S H≤reporterConstant H*base S := by
  have hd := driver_time_bound S (2*H+1)
  have hB : 1≤base S := by unfold base; omega
  have hcount : S.front.count≤base S := by unfold base; omega
  have hrow := Nat.mul_le_mul_right (LightTernaryMomentRow.time H+200) hcount
  have hconst := Nat.mul_le_mul_left 500 hB
  unfold LightWeightedGlobalMomentReporter.time LightTernaryMomentBatch.time reporterConstant
  nlinarith only [hd,hrow,hconst]

end ThreeSum.WeightedGlobalMomentReporterBudget
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/


