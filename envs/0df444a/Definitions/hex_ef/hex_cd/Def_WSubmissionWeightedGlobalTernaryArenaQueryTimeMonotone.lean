-- Prove2me | Definitions.hex_ef.hex_cd.Def_WSubmissionWeightedGlobalTernaryArenaQueryTimeMonotone
-- name    : WSubmissionWeightedGlobalTernaryArenaQueryTimeMonotone
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-14T23:12:03.335861+00:00
-- url     : https://prove2.me/theorems/efcdf22e-7682-575e-b47e-0ba3bce73caa
-- title:
--   W module Submission.Weighted.Global.TernaryArenaQueryTimeMonotone
-- statement:
--   Deterministic integer 3SUM in O(n^1.9202794081847461) word-RAM time: a single word-RAM program decides 3SUM on every instance, and for every kappa its running time is O(n^r) with r = 19202794081847461/10^16 on inputs of polynomial magnitude, for all sufficiently large word sizes. The internal threshold is 1920279408184742288378697551909589122/10^36, strictly below the stated rational. mvp593/math 3sum.
-- source:
--   mvp593/math 3sum/publish (Apache-2.0; Wang Jiong-han weighted cache, c0ldzy17/floration ternary construction, Wharton/Bojnal; benchmark Alman-Vassilevska Williams via Anthropic). Lean v4.33.1 native. Internal exponent 1920279408184742288378697551909589122/10^36; mission specialization at 19202794081847461/10^16 by norm_num.

import Definitions.hex_1e.hex_ae.Def_WSubmissionWeightedGlobalBank
import Definitions.hex_b7.hex_62.Def_WSubmissionWeightedGlobalTernaryArenaQueryTime
import Definitions.hex_f0.hex_4b.Def_WSubmissionWeightedGlobalTernaryArenaPostSelection
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
/-
Adapted from proof-factory/3sum-bound, commit
8af82141280754b0c46d3dacb926426265da6f99. Apache-2.0.
Global caller migration for weighted caches and the new rational type.
This source is a proof obligation until it has passed Lean checking.
-/

noncomputable section
namespace ThreeSum.WeightedGlobalArenaQueryTimeMonotone
open WeightedGlobalArenaSourceSetup WeightedGlobalCoverGoodMaps WeightedGlobalLocalParameters TernaryJointType
variable {p m F r : ℕ} [Fact p.Prime]
set_option maxHeartbeats 6000000

/-- Physical source keys, addresses and requester values do not enter the
query runtime; only the common coefficient magnitude can increase it. -/
theorem prepared {V W : ℕ} (I I' : Input) (hV : V≤W) (Q : TritWord (N m r)) :
    LightWeightedPreparedWanted.time
      (nearConfig (m:=m) (r:=r) I false V) (nearConfig (m:=m) (r:=r) I true V) Q≤
    LightWeightedPreparedWanted.time
      (nearConfig (m:=m) (r:=r) I' false W) (nearConfig (m:=m) (r:=r) I' true W) Q := by
  have hE : WeightedGlobalFrontendResources.eulerBound (N m r) V≤
      WeightedGlobalFrontendResources.eulerBound (N m r) W := by
    unfold WeightedGlobalFrontendResources.eulerBound WeightedGlobalFrontendResources.sourceZeta
    gcongr
  have hl := Nat.log_mono_right (b:=2) (Nat.add_le_add_right hE 1)
  unfold LightWeightedPreparedWanted.time LightWeightedWantedQuery.time
    LightWeightedNearPair.pairTime LightWeightedNearPair.time LightWeightedNearSource.time
    LightTernaryEulerMemo.time LightTernaryEulerScan.time LightTernaryEulerRow.fillTime
    LightTernaryEulerRow.time LightTernaryDivide.time LightOutputDecodeDivide.budget
  dsimp only [nearConfig,WeightedGlobalArenaFrontendResources.config]
  gcongr

theorem query {V W : ℕ} (I I' : Input) (hV : V≤W) :
    WeightedGlobalArenaCountReady.queryTime (m:=m) (r:=r) I V≤
      WeightedGlobalArenaCountReady.queryTime (m:=m) (r:=r) I' W := by
  classical
  unfold WeightedGlobalArenaCountReady.queryTime
  apply Finset.sup_le
  intro Q hQ
  exact (prepared I I' hV Q).trans (Finset.le_sup (f:=fun Q =>
    LightWeightedPreparedWanted.time (nearConfig (m:=m) (r:=r) I' false W)
      (nearConfig (m:=m) (r:=r) I' true W) Q) hQ)

theorem value (maps : Fin F→Weight m p) (cap : ℕ) (I I' : Input)
    (hB : I.nB≤I'.nB) (hC : I.nC≤I'.nC) (hw : I.weightCap≤I'.weightCap) :
    valueCap (r:=r) maps cap I≤valueCap (r:=r) maps cap I' := by
  unfold valueCap
  gcongr

theorem counts (maps : Fin F→Weight m p) (cap : ℕ) (I I' : Input)
    (hB : I.nB≤I'.nB) (hC : I.nC≤I'.nC) (hw : I.weightCap≤I'.weightCap) :
    WeightedGlobalArenaCountReady.queryTime (m:=m) (r:=r) I (valueCap (r:=r) maps cap I)≤
      WeightedGlobalArenaCountReady.queryTime (m:=m) (r:=r) I' (valueCap (r:=r) maps cap I') :=
  query I I' (value maps cap I I' hB hC hw)

/-- Singleton compaction lowers the actual native query coefficient bound;
the target hash and compact source values may vary freely. -/
theorem selected {J : ℕ} (maps : Fin F→Weight m p) (cap : ℕ) (I : Input)
    (U radix nA : ℕ)
    (H : (TernarySignedReduction.Coordinate J→ZMod p)→ₗ[ZMod p] (Fin r→ZMod p))
    (A B C : ℕ→ℤ) (keysB keysC : ℕ→ℕ) :
    let I' := WeightedGlobalArenaPostSelection.selectedInput I U radix nA H A B C keysB keysC
    WeightedGlobalArenaCountReady.queryTime (m:=m) (r:=r) I' (valueCap (r:=r) maps cap I')≤
      WeightedGlobalArenaCountReady.queryTime (m:=m) (r:=r) I (valueCap (r:=r) maps cap I) := by
  apply counts
  · exact LightOriginalSurvivors.length_le keysB I.nB
  · exact LightOriginalSurvivors.length_le keysC I.nC
  · exact le_rfl

end ThreeSum.WeightedGlobalArenaQueryTimeMonotone
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/


