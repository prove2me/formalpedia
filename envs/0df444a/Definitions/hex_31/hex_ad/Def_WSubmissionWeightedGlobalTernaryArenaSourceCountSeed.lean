-- Prove2me | Definitions.hex_31.hex_ad.Def_WSubmissionWeightedGlobalTernaryArenaSourceCountSeed
-- name    : WSubmissionWeightedGlobalTernaryArenaSourceCountSeed
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-14T19:42:10.723626+00:00
-- url     : https://prove2.me/theorems/31ad4be2-2621-5aed-ad65-962e977ee33b
-- title:
--   W module Submission.Weighted.Global.TernaryArenaSourceCountSeed
-- statement:
--   Deterministic integer 3SUM in O(n^1.9202794081847461) word-RAM time: a single word-RAM program decides 3SUM on every instance, and for every kappa its running time is O(n^r) with r = 19202794081847461/10^16 on inputs of polynomial magnitude, for all sufficiently large word sizes. The internal threshold is 1920279408184742288378697551909589122/10^36, strictly below the stated rational. mvp593/math 3sum.
-- source:
--   mvp593/math 3sum/publish (Apache-2.0; Wang Jiong-han weighted cache, c0ldzy17/floration ternary construction, Wharton/Bojnal; benchmark Alman-Vassilevska Williams via Anthropic). Lean v4.33.1 native. Internal exponent 1920279408184742288378697551909589122/10^36; mission specialization at 19202794081847461/10^16 by norm_num.

import Definitions.hex_1e.hex_ae.Def_WSubmissionWeightedGlobalBank
import Definitions.hex_1c.hex_dd.Def_WSubmissionWeightedGlobalTernaryArenaSourceSeed
import Definitions.hex_f0.hex_d7.Def_WSubmissionWeightedGlobalTernaryArenaCountReady
import Definitions.hex_e5.hex_bd.Def_WSubmissionWeightedGlobalTernarySourceCountWeightSeed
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
namespace ThreeSum.WeightedGlobalArenaSourceCountSeed
open Light TernaryJointType WeightedGlobalLocalParameters WeightedGlobalCoverGoodMaps
open WeightedGlobalArenaSourceSetup WeightedGlobalNativeCompleteFrontend WeightedGlobalArenaLayout
variable {p m F r : ℕ} [Fact p.Prime]
set_option maxHeartbeats 6000000

/-- Literal immutable inputs retained across all actual signed channel calls. -/
structure Reads (maps : Fin F→Weight m p) (τ : ℕ) (I : Input) (μ : ℕ→ℤ) : Prop where
  left : ∀i<I.nB, μ (addr I.free I.capacity 16+i)=I.leftInput i
  right : ∀i<I.nC, μ (addr I.free I.capacity 17+i)=I.rightInput i
  leftBound : ∀i<I.nB, |I.leftInput i|≤(p*(p+1)^r : ℕ)
  rightBound : ∀i<I.nC, |I.rightInput i|≤(p*(p+1)^r : ℕ)
  codes : Seg μ I.prefixFree ((bankCodes m r).map (fun c => (c : ℤ)))
  powers : LightSubsetAddress.Powers μ (I.prefixFree+4^(N m r)) (2*N m r)
  wanted : Seg μ (addr I.free I.capacity 19) (TernaryWantedBatchIndex.cells (entries (r := r) maps τ I))

theorem seed {lim : Limits} {d : ℕ} (maps : Fin F→Weight m p) (τ cap : ℕ)
    (localQ : WeightedGlobalGoodOutputCatalog.Output m) (I : Input) (μ : ℕ→ℤ)
    (leftWeight rightWeight : ℕ→ℤ) (hF : 1<F) (hN : 0<N m r)
    (hw : (lim.space : ℤ)≤lim.word)
    (C : WeightedGlobalArenaCountReady.Capacity (lim := lim) (d := d+1) (r := r) maps τ cap I)
    (hnB : I.nB≤I.capacity) (hnC : I.nC≤I.capacity)
    (hprefix : I.prefixFree+4^(N m r)+(2*N m r+1)≤addr I.free I.capacity 28)
    (hlocal : ∀right, 0<(localRecords maps cap right).length)
    (G : ∀right, WeightedGlobalArenaSourceLayout.Geometry (source (r := r) maps cap I right) lim.space)
    (W : ∀right, WeightedGlobalArenaSourceControls.Controls (r := r) maps cap I right lim (d+1))
    (M : Reads (r := r) maps τ I μ)
    (hleft : ∀i<I.nB, |leftWeight i|≤(I.weightCap : ℤ))
    (hright : ∀i<I.nC, |rightWeight i|≤(I.weightCap : ℤ)) :
    WeightedSourceCountExecutionFactory.Seed (setup (r := r) maps τ cap localQ I) lim d
      (addr I.free I.capacity 28) μ leftWeight rightWeight := by
  have hnb := WeightedGlobalArenaCountReady.bank_size hN
  have hfour : 4^(N m r)=2^(2*N m r) := by rw [Nat.pow_mul]
  have hbank : I.prefixFree+nb m r≤addr I.free I.capacity 28 := by omega
  have h28_30 : addr I.free I.capacity 28≤addr I.free I.capacity 30 := before (by decide) (by omega : 0≤I.capacity)
  have hgroup : F^r*nb m r+1≤lim.space := by
    have hp := C.powers
    have hs := C.endSpace
    have hg := C.bankValues
    unfold finish addr slots at hs
    omega
  have mem (right : Bool) : WeightedGlobalArenaSourceSeed.Memory (r := r) maps cap I right lim μ
      (if right then rightWeight else leftWeight) := by
    refine {
      nonempty:=hlocal right
      sourceBefore:=?_
      weightsBefore:=?_
      bankBefore:=?_
      powersBefore:=?_
      groupSpace:=hgroup
      bankSize:=hnb
      input:=?_
      inputBound:=?_
      weights:=?_
      codes:=M.codes
      powers:=M.powers }
    · cases right
      · exact before (by decide) hnB
      · exact before (by decide) hnC
    · cases right
      · exact before (by decide) hnB
      · exact before (by decide) hnC
    · cases right
      · exact hbank.trans (before (by decide) (by omega : 0≤I.capacity))
      · exact hbank.trans (before (by decide) (by omega : 0≤I.capacity))
    · cases right
      · exact hprefix.trans (before (by decide) (by omega : 0≤I.capacity))
      · exact hprefix.trans (before (by decide) (by omega : 0≤I.capacity))
    · cases right
      · exact M.left
      · exact M.right
    · cases right
      · exact M.leftBound
      · exact M.rightBound
    · cases right
      · exact hleft
      · exact hright
  refine {
    layout:=?_
    left:=WeightedGlobalArenaSourceSeed.seed maps cap I false hF hw (G false) (W false) (mem false)
    right:=WeightedGlobalArenaSourceSeed.seed maps cap I true hF hw (G true) (W true) (mem true)
    front:=WeightedGlobalArenaCountReady.ready maps τ cap localQ I μ leftWeight rightWeight hF hN hw C M.codes M.wanted hleft hright
    leftInputBefore:=before (by decide) hnB
    leftCodesBefore:=hbank
    leftPowersBefore:=hprefix
    rightInputBefore:=before (by decide) hnC
    rightCodesBefore:=hbank
    rightPowersBefore:=hprefix
    frontCodesBefore:=hbank
    frontRecordsBefore:=before (by decide) C.records
    boundaryBefore:=h28_30
    depth:=by have := C.depth; omega }
  refine {
    leftBank:=rfl
    rightBank:=rfl
    leftGroups:=rfl
    rightGroups:=rfl
    leftValues:=rfl
    rightValues:=rfl
    leftBeforeRight:=before (by decide) (by omega : 0≤I.capacity)
    leftBeforeFront:=before (by decide) (by omega : 0≤I.capacity)
    leftValuesEnd:=before (by decide) C.bankValues
    rightInputBefore:=before (by decide) hnC
    rightWeightsBefore:=before (by decide) hnC
    rightCodesBefore:=hbank.trans h28_30
    rightPowersBefore:=hprefix.trans h28_30
    frontCodesBefore:=hbank.trans h28_30
    frontRecordsBefore:=before (by decide) C.records }

end ThreeSum.WeightedGlobalArenaSourceCountSeed
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/


