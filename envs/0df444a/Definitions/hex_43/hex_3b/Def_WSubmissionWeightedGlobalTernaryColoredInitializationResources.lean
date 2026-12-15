-- Prove2me | Definitions.hex_43.hex_3b.Def_WSubmissionWeightedGlobalTernaryColoredInitializationResources
-- name    : WSubmissionWeightedGlobalTernaryColoredInitializationResources
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-14T23:39:26.41908+00:00
-- url     : https://prove2.me/theorems/433b96d7-b02a-59e0-8b7c-d29f18e38d23
-- title:
--   W module Submission.Weighted.Global.TernaryColoredInitializationResources
-- statement:
--   Deterministic integer 3SUM in O(n^1.9202794081847461) word-RAM time: a single word-RAM program decides 3SUM on every instance, and for every kappa its running time is O(n^r) with r = 19202794081847461/10^16 on inputs of polynomial magnitude, for all sufficiently large word sizes. The internal threshold is 1920279408184742288378697551909589122/10^36, strictly below the stated rational. mvp593/math 3sum.
-- source:
--   mvp593/math 3sum/publish (Apache-2.0; Wang Jiong-han weighted cache, c0ldzy17/floration ternary construction, Wharton/Bojnal; benchmark Alman-Vassilevska Williams via Anthropic). Lean v4.33.1 native. Internal exponent 1920279408184742288378697551909589122/10^36; mission specialization at 19202794081847461/10^16 by norm_num.

import Definitions.hex_1e.hex_ae.Def_WSubmissionWeightedGlobalBank
import Definitions.hex_34.hex_3c.Def_WSubmissionWeightedGlobalTernaryColoredLoopSetup
import Definitions.hex_6f.hex_6c.Def_WSubmissionThreeSumApspLangCalls
import Definitions.hex_aa.hex_4a.Def_WSubmissionThreeSumApspLangLibLogs
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
/-
Adapted from proof-factory/3sum-bound, commit
8af82141280754b0c46d3dacb926426265da6f99. Apache-2.0.
Global caller migration for weighted caches and the new rational type.
This source is a proof obligation until it has passed Lean checking.
-/

noncomputable section
namespace ThreeSum.WeightedGlobalColoredInitializationResources
open Light WeightedGlobalConcreteProfile WeightedGlobalColoredLoopSetup WeightedGlobalArenaLayout WeightedGlobalLocalParameters
set_option maxHeartbeats 2000000
set_option maxRecDepth 24000
variable {κ : ℕ}

structure Bounds (P : Profile κ) (n free : ℕ) (A B C : List ℤ) (lim : Limits) (depth : ℕ) : Prop where
  hardware : (WeightedGlobalArenaAllocationResources.need P.allocation n (n^κ)).Ok lim
    (input P n free A B C).free (depth+4)
  finish : WeightedGlobalArenaLayout.finish (input P n free A B C).free (cells P n)≤lim.space
  inputWord : ((n+n^κ:ℕ):ℤ)+1≤lim.word
  exponentWord : (P.allocation.E:ℤ)≤lim.word
  menu : q P n*q P n≤cells P n
  constants : P.p+4^fixedLength P.m+P.F≤cells P n
  budgetWord : (LightTernaryInitialBudgets.word P.K P.radix (P.p^(2*P.K)) P.drift P.scale
    n (J P n) (A.length*2^(J P n)):ℤ)≤lim.word
  depthBound : depth+1<lim.depth

/-- The literal per-color resource need supplies every scalar and pointer
condition for the two actual initialization calls and subsequent prefix call. -/
theorem bounds {lim : Limits} {depth : ℕ} (P : Profile κ) (n free : ℕ) (A B C : List ℤ)
    (hneed : (P.colorNeed n (n^κ)).Ok lim free depth)
    (hmeta : WeightedGlobalPreparedOriginals.Metadata n (n^κ) A B C) :
    Bounds P n free A B C lim depth := by
  have hs : (WeightedGlobalArenaAllocationResources.need P.allocation n (n^κ)).Ok lim
      (input P n free A B C).free (depth+100) :=
    WeightedGlobalColoredSolverNeed.arena_ok P.allocation hneed hmeta.lengthA hmeta.lengthB hmeta.lengthC
  have ho := WeightedGlobalArenaAllocationResources.ok P.allocation hs
  have hc := P.allocation.constants n (n^κ)
  have hwC : (cells P n:ℤ)≤lim.word := ho.2.1
  have hi : n+n^κ+1≤cells P n := hc.2.2
  have hinit := WeightedGlobalColoredSolverNeed.initial_word P.allocation n (n^κ)
    (A.length*2^(J P n)) (Nat.mul_le_mul_right _ hmeta.lengthA)
  have hq := WeightedGlobalArenaAllocationResources.menu_square P.allocation n (n^κ) 0 (Nat.zero_le _)
  refine {
    hardware:=hs.mono le_rfl le_rfl (by omega)
    finish:=ho.1
    inputWord:=?_
    exponentWord:=(Int.ofNat_le.mpr hc.2.1).trans hwC
    menu:=by simpa only [q,dim,pow_two,cells] using hq
    constants:=WeightedGlobalColoredSolverNeed.initialization_constants P.allocation n (n^κ)
    budgetWord:=(Int.ofNat_le.mpr hinit).trans hwC
    depthBound:=by have hh:=ho.2.2.1;omega }
  have hh := (Int.ofNat_le.mpr hi).trans hwC
  push_cast at hh
  exact hh

end ThreeSum.WeightedGlobalColoredInitializationResources
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/


