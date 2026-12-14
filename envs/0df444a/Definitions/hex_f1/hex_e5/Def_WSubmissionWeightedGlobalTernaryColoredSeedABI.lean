-- Prove2me | Definitions.hex_f1.hex_e5.Def_WSubmissionWeightedGlobalTernaryColoredSeedABI
-- name    : WSubmissionWeightedGlobalTernaryColoredSeedABI
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-14T21:58:05.976957+00:00
-- url     : https://prove2.me/theorems/f1e5000f-51cf-55e2-832a-9dfc3c73a374
-- title:
--   W module Submission.Weighted.Global.TernaryColoredSeedABI
-- statement:
--   Deterministic integer 3SUM in O(n^1.9202794081847461) word-RAM time: a single word-RAM program decides 3SUM on every instance, and for every kappa its running time is O(n^r) with r = 19202794081847461/10^16 on inputs of polynomial magnitude, for all sufficiently large word sizes. The internal threshold is 1920279408184742288378697551909589122/10^36, strictly below the stated rational. mvp593/math 3sum.
-- source:
--   mvp593/math 3sum/publish (Apache-2.0; Wang Jiong-han weighted cache, c0ldzy17/floration ternary construction, Wharton/Bojnal; benchmark Alman-Vassilevska Williams via Anthropic). Lean v4.33.1 native. Internal exponent 1920279408184742288378697551909589122/10^36; mission specialization at 19202794081847461/10^16 by norm_num.

import Definitions.hex_1e.hex_ae.Def_WSubmissionWeightedGlobalBank
import Definitions.hex_80.hex_b4.Def_WSubmissionWeightedGlobalLightTernaryColoredInitializationProof
import Definitions.hex_cd.hex_d4.Def_WSubmissionWeightedGlobalTernaryArenaInitialSeedHeader
import Definitions.hex_a9.hex_fc.Def_WSubmissionWeightedGlobalTernaryPreparedOriginals
import Definitions.hex_6a.hex_7b.Def_WSubmissionThreeSumApspLangRegions
import Definitions.hex_aa.hex_4a.Def_WSubmissionThreeSumApspLangLibLogs
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
/-
Adapted from proof-factory/3sum-bound, commit
8af82141280754b0c46d3dacb926426265da6f99. Apache-2.0.
Global caller migration for weighted caches and the new rational type.
This source is a proof obligation until it has passed Lean checking.
-/

noncomputable section
namespace ThreeSum.WeightedGlobalColoredSeedABI
open Light WeightedGlobalArenaLayout WeightedGlobalArenaSourceSetup WeightedGlobalArenaSeedCandidate
open LightWeightedGlobalSeedScoreFactory LightWeightedGlobalControllerFactory LightWeightedGlobalPrefixFinish
open LightWeightedGlobalColoredInitializationProof
set_option maxHeartbeats 4000000
set_option maxRecDepth 24000

theorem budgeted_header (C : Config) (seedCount newSpan K bDigit n nO : ℕ) :
    budgetedValues (header C seedCount 1 1 1 0 0 0 newSpan) K bDigit n C.J nO=
      header C seedCount 1 1 1 (n^2) (n^2) (LightTernaryInitialBudgets.initial K bDigit n C.J nO) newSpan :=by
  apply List.ext_getElem
  · simp [budgetedValues]
  · intro i hi hi'
    have hi48 : i<48:=by simpa [budgetedValues] using hi
    interval_cases i <;>
      simp [budgetedValues,budgetValues,header,LightWeightedGlobalSeedController.args,Config.argv,withSeed,
        LightWeightedGlobalSeedScore.args,Nat.pow_two]

/-- The actual runtime twenty-three inputs, including duplicate signed/tagged
matrix pointers, yield the canonical seed template. -/
theorem template (I : Input) (A : Inputs) (p n U R F q : ℕ)
    (hleft : A.leftTagged=A.Bmatrix) (hright : A.rightTagged=A.Cmatrix) :
    LightWeightedGlobalArenaTemplate.seedValues
      (frame (values n U I.free A.Bmatrix I.nB A.Cmatrix I.nC A.Omatrix I.requesterCount A.positions A.menu A.J p R F q))
      I.free I.capacity=header (config p 0 I A 0) (q*q) 1 1 1 0 0 0 (addr I.free I.capacity 8) :=by
  simpa only [values,LightWeightedGlobalArenaTemplate.args,hleft,hright,Nat.cast_add,Nat.cast_zero] using
    WeightedGlobalArenaInitialSeedHeader.template_values I A p (n+U) R F q

end ThreeSum.WeightedGlobalColoredSeedABI


