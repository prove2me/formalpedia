-- Prove2me | Definitions.hex_ea.hex_66.Def_WSubmissionWeightedGlobalTernaryColoredProgramIdentity
-- name    : WSubmissionWeightedGlobalTernaryColoredProgramIdentity
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-14T23:39:55.551512+00:00
-- url     : https://prove2.me/theorems/ea660998-f134-5019-91e3-733d2b1cfa96
-- title:
--   W module Submission.Weighted.Global.TernaryColoredProgramIdentity
-- statement:
--   Deterministic integer 3SUM in O(n^1.9202794081847461) word-RAM time: a single word-RAM program decides 3SUM on every instance, and for every kappa its running time is O(n^r) with r = 19202794081847461/10^16 on inputs of polynomial magnitude, for all sufficiently large word sizes. The internal threshold is 1920279408184742288378697551909589122/10^36, strictly below the stated rational. mvp593/math 3sum.
-- source:
--   mvp593/math 3sum/publish (Apache-2.0; Wang Jiong-han weighted cache, c0ldzy17/floration ternary construction, Wharton/Bojnal; benchmark Alman-Vassilevska Williams via Anthropic). Lean v4.33.1 native. Internal exponent 1920279408184742288378697551909589122/10^36; mission specialization at 19202794081847461/10^16 by norm_num.

import Definitions.hex_1e.hex_ae.Def_WSubmissionWeightedGlobalBank
import Definitions.hex_34.hex_3c.Def_WSubmissionWeightedGlobalTernaryColoredLoopSetup
import Definitions.hex_82.hex_57.Def_WSubmissionWeightedGlobalTernaryColoredPrefixCall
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
namespace ThreeSum.WeightedGlobalColoredProgramIdentity
open Light WeightedGlobalConcreteProfile WeightedGlobalArenaSourceSetup
variable {κ : ℕ}

def libraries (P : Profile κ) : Program :=
  LightWeightedGlobalColoredSolver.libraries P.radix P.allocation.D P.allocation.E P.K P.radix
    (P.p^(2*P.K)) P.drift P.scale P.p (4^WeightedGlobalLocalParameters.fixedLength P.m) P.F
    (WeightedGlobalGoodOutputCatalog.raws P.maps P.threshold) (WeightedGlobalGoodOutputCatalog.wordCodes P.maps P.threshold)
    (WeightedGlobalGoodOutputCatalog.mapCodes P.maps P.threshold)
    ((WeightedGlobalExecutable.leftRecords P.maps P.cap).map (TernaryCanonicalDictionaries.native false P.maps))
    ((WeightedGlobalExecutable.leftRecords P.maps P.cap).map TernaryCanonicalDictionaries.wordCode)
    ((WeightedGlobalExecutable.leftRecords P.maps P.cap).map TernaryCanonicalDictionaries.mapCode)
    ((WeightedGlobalExecutable.rightRecords P.maps P.cap).map (TernaryCanonicalDictionaries.native true P.maps))
    ((WeightedGlobalExecutable.rightRecords P.maps P.cap).map TernaryCanonicalDictionaries.wordCode)
    ((WeightedGlobalExecutable.rightRecords P.maps P.cap).map TernaryCanonicalDictionaries.mapCode)

def driver (P : Profile κ) : Stmt :=
  LightWeightedGlobalColoredSolver.body (252+WeightedGlobalExecutable.reportingMain (p:=P.p) P.K)
    P.m P.F P.p (WeightedGlobalLocalParameters.fixedAlpha P.m 2) (alphaRank P.m)
    (TernaryCodeSemantics.address P.output.val) (4^WeightedGlobalLocalParameters.fixedLength P.m)
    (P.p^(2*P.K)) P.drift P.scale (WeightedGlobalLocalParameters.fixedLength P.m)

def suffix (P : Profile κ) : Program :=
  (WeightedGlobalExecutable.reporting P.maps P.cap P.K).map (ReportingHostRelocation.relocate 252)++[driver P]

@[simp] theorem libraries_length (P : Profile κ) : (libraries P).length=252 := by
  unfold libraries
  exact LightWeightedGlobalColoredSolver.libraries_length _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _

theorem color_eq (P : Profile κ) : P.color=libraries P++suffix P := by
  unfold Profile.color WeightedGlobalExecutable.color LightWeightedGlobalColoredSolver.program
  change (libraries P++(WeightedGlobalExecutable.reporting P.maps P.cap P.K).map
    (ReportingHostRelocation.relocate (libraries P).length))++[_]=_
  rw [libraries_length]
  simp only [suffix,driver,List.append_assoc,LightWeightedGlobalColoredSolver.libraries_length,Profile.drift,Profile.scale]

/-- Runtime source counts, keys and pointers do not change the compiled
reporter's six local dictionaries. -/
theorem reporting (P : Profile κ) (r : ℕ) (I : Input) :
    let S:=setup (r:=r) P.maps P.threshold P.cap P.output I
    WeightedGlobalExecutable.reporting P.maps P.cap P.K=
      LightWeightedGlobalPreparedPostSelection.closedProgram S.left.xs S.left.ys S.left.zs
        S.right.xs S.right.ys S.right.zs P.H := by
  rfl

/-- Exact body lookup for the concrete per-color program. -/
theorem main_lookup (P : Profile κ) :
    P.color[WeightedGlobalExecutable.colorMain (p:=P.p) P.K]?=
      some (LightWeightedGlobalColoredSolver.body (252+WeightedGlobalExecutable.reportingMain (p:=P.p) P.K)
        P.m P.F P.p (WeightedGlobalLocalParameters.fixedAlpha P.m 2)
        (WeightedGlobalArenaSourceSetup.alphaRank P.m) (TernaryCodeSemantics.address P.output.val)
        (4^(WeightedGlobalLocalParameters.fixedLength P.m)) (P.p^(2*P.K)) P.drift P.scale
        (WeightedGlobalLocalParameters.fixedLength P.m)) := by
  have hh:=WeightedGlobalColoredPrefixCall.main_lookup P.radix P.allocation.D P.allocation.E P.K P.radix
    (P.p^(2*P.K)) P.drift P.scale P.p (4^(WeightedGlobalLocalParameters.fixedLength P.m)) P.F P.m
    (WeightedGlobalLocalParameters.fixedAlpha P.m 2) (WeightedGlobalArenaSourceSetup.alphaRank P.m)
    (TernaryCodeSemantics.address P.output.val) (WeightedGlobalLocalParameters.fixedLength P.m)
    (WeightedGlobalGoodOutputCatalog.raws P.maps P.threshold) (WeightedGlobalGoodOutputCatalog.wordCodes P.maps P.threshold)
    (WeightedGlobalGoodOutputCatalog.mapCodes P.maps P.threshold)
    ((WeightedGlobalExecutable.leftRecords P.maps P.cap).map (TernaryCanonicalDictionaries.native false P.maps))
    ((WeightedGlobalExecutable.leftRecords P.maps P.cap).map TernaryCanonicalDictionaries.wordCode)
    ((WeightedGlobalExecutable.leftRecords P.maps P.cap).map TernaryCanonicalDictionaries.mapCode)
    ((WeightedGlobalExecutable.rightRecords P.maps P.cap).map (TernaryCanonicalDictionaries.native true P.maps))
    ((WeightedGlobalExecutable.rightRecords P.maps P.cap).map TernaryCanonicalDictionaries.wordCode)
    ((WeightedGlobalExecutable.rightRecords P.maps P.cap).map TernaryCanonicalDictionaries.mapCode)
    (WeightedGlobalExecutable.reporting P.maps P.cap P.K) (WeightedGlobalExecutable.reportingMain (p:=P.p) P.K)
  simpa only [Profile.color,WeightedGlobalExecutable.color,WeightedGlobalExecutable.colorMain,
    WeightedGlobalExecutable.reporting_length,Profile.H,Profile.drift,Profile.scale] using hh

end ThreeSum.WeightedGlobalColoredProgramIdentity
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/


