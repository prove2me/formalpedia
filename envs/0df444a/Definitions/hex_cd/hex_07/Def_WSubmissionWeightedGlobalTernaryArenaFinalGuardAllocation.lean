-- Prove2me | Definitions.hex_cd.hex_07.Def_WSubmissionWeightedGlobalTernaryArenaFinalGuardAllocation
-- name    : WSubmissionWeightedGlobalTernaryArenaFinalGuardAllocation
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-14T23:10:30.892472+00:00
-- url     : https://prove2.me/theorems/cd074e46-996e-550f-b382-30c950bd7e6d
-- title:
--   W module Submission.Weighted.Global.TernaryArenaFinalGuardAllocation
-- statement:
--   Deterministic integer 3SUM in O(n^1.9202794081847461) word-RAM time: a single word-RAM program decides 3SUM on every instance, and for every kappa its running time is O(n^r) with r = 19202794081847461/10^16 on inputs of polynomial magnitude, for all sufficiently large word sizes. The internal threshold is 1920279408184742288378697551909589122/10^36, strictly below the stated rational. mvp593/math 3sum.
-- source:
--   mvp593/math 3sum/publish (Apache-2.0; Wang Jiong-han weighted cache, c0ldzy17/floration ternary construction, Wharton/Bojnal; benchmark Alman-Vassilevska Williams via Anthropic). Lean v4.33.1 native. Internal exponent 1920279408184742288378697551909589122/10^36; mission specialization at 19202794081847461/10^16 by norm_num.

import Definitions.hex_1e.hex_ae.Def_WSubmissionWeightedGlobalBank
import Definitions.hex_1a.hex_79.Def_WSubmissionWeightedGlobalTernaryArenaFinalBounds
import Definitions.hex_cf.hex_d0.Def_WSubmissionWeightedGlobalTernaryArenaPostCertificate
import Definitions.hex_85.hex_6e.Def_WSubmissionWeightedGlobalTernaryArenaSourceArithmetic
import Definitions.hex_ba.hex_ac.Def_WSubmissionThreeSumApspLangTactics
import Definitions.hex_6a.hex_7b.Def_WSubmissionThreeSumApspLangRegions
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
/-
Adapted from proof-factory/3sum-bound, commit
8af82141280754b0c46d3dacb926426265da6f99. Apache-2.0.
Global caller migration for weighted caches and the new rational type.
This source is a proof obligation until it has passed Lean checking.
-/

noncomputable section
namespace ThreeSum.WeightedGlobalArenaFinalGuardAllocation
open Light WeightedGlobalArenaLayout WeightedGlobalArenaSourceSetup WeightedGlobalArenaPrefixFootprints
open WeightedGlobalCoverGoodMaps WeightedGlobalLocalParameters WeightedGlobalArenaAllocation
set_option maxHeartbeats 10000000
set_option maxRecDepth 24000
variable {p m F r : ℕ} [Fact p.Prime]

theorem prefix_cells (maps : Fin F→Weight m p) (τ cap M b K H drift scale n U r : ℕ) :
    4^(N m r)+(2*N m r+1)≤(numbers maps τ cap M b K H drift scale n U r).prefixCells := by
  have hn : N m r=fixedLength m*r := by unfold N; ring
  rw [hn,pow_mul]
  dsimp only [numbers]
  omega

/-- All final scalar guards come from the actual fixed arena allocation.
Only the literal family cover and a charged query-time upper bound remain
as mathematical parameters; there is no execution or source-model oracle. -/
theorem guards {lim : Limits} {d M b K H drift scale n U nB nC : ℕ}
    (maps : Fin F→Weight m p) (τ cap : ℕ) (Q : WeightedGlobalGoodOutputCatalog.Output m)
    (Alloc : Allocation maps τ cap M b K H drift scale) (I : Input)
    (hok : (WeightedGlobalArenaAllocationResources.need Alloc n U).Ok lim I.free d)
    (hcap : I.capacity=capacity Alloc.D Alloc.E (n+U))
    (hr : r≤Nat.clog M (n^2)) (hM : 1<M) (hF : 1<F) (hN : 0<N m r)
    (hnB : nB≤n) (hnC : nC≤n) (hIB : I.nB≤nB) (hIC : I.nC≤nC)
    (hO : I.requesterCount≤n*2^(LightWeightedGlobalDimensions.J M b n U))
    (hweight : I.weightCap=weight H (4^fixedLength m) U)
    (hprefix : I.prefixFree=addr I.free I.capacity 13)
    (hcover : ∀a b : ZMod p, ∃i, WeightedGlobalCoverFrequency.Covers m p cap τ (maps i) (a,b))
    (htime : WeightedGlobalArenaCountReady.queryTime (m := m) (r := r) I
      (valueCap (r := r) maps cap I)≤I.queryTime) :
    WeightedGlobalArenaPostCertificate.Guards (r := r) maps τ cap Q I lim d M n U H nB nC := by
  have HC : Fits I.capacity (numbers maps τ cap M b K H drift scale n U r) := by
    rw [hcap]
    exact Alloc.fits n U r hr
  obtain ⟨hend,hword,hdepth,hw⟩ := WeightedGlobalArenaAllocationResources.ok Alloc hok
  rw [←hcap] at hend hword hdepth
  have hB : I.nB≤n := hIB.trans hnB
  have hC : I.nC≤n := hIC.trans hnC
  have hCells := WeightedGlobalArenaFinalBounds.cells (r := r) maps τ cap M b K H drift scale I n U hO
  have hmatrix := hCells.1.trans HC.reporterCells
  have hterms := hCells.2.1.trans HC.reporterCells
  have hsize : 4*n+2≤I.capacity := hCells.2.2.1.trans HC.reporterCells
  have hcounts : nB+3*nC+1≤I.capacity := by omega
  have hCc : nC+1≤I.capacity := by omega
  have hweights : I.weightCap≤weight H (4^fixedLength m) U := hweight.le
  have hd6 : d+6+I.capacity≤lim.depth := by omega
  have CC := WeightedGlobalArenaFrontBounds.capacity maps τ cap M b K H drift scale I n U hB hC hO
    hweights HC hend hprefix hword hd6 htime
  have hpowerCells := (prefix_cells maps τ cap M b K H drift scale n U r).trans HC.prefixCells
  have hprefixEnd : I.prefixFree+4^(N m r)+(2*N m r+1)≤addr I.free I.capacity 16 := by
    rw [hprefix]
    simpa only [Nat.add_assoc] using (before (i := 13) (j := 16) (by decide) hpowerCells)
  have hbankEnd : I.prefixFree+nb m r≤addr I.free I.capacity 16 := by
    have hb := WeightedGlobalArenaSourceControlBudget.bank_le m r
    omega
  have hscalar : WeightedGlobalArenaArgumentWords.scalarControl m p F r (entries (r := r) maps τ I).length≤I.capacity := by
    exact (WeightedGlobalArenaFinalBounds.scalars maps τ cap M b K H drift scale I n U hO).trans
      (by rw [hcap]; exact Alloc.bound n U r hr)
  have hBcap : I.nB≤I.capacity := by omega
  have hCcap : I.nC≤I.capacity := by omega
  have hBspace : addr I.free I.capacity 10+I.nB≤lim.space := region_space (by decide) hBcap hend
  have hCspace : addr I.free I.capacity 16+nB+1+2*nC+I.nC≤lim.space := by
    have he : addr I.free I.capacity 17≤lim.space := region_space (len := 0) (by decide) (by omega) hend
    unfold addr at *
    omega
  have hArgs := WeightedGlobalArenaArgumentWords.args_word maps τ cap Q I hw hend hscalar hBcap hCcap
    (hprefixEnd.trans (region_space (len := 0) (by decide) (by omega) hend)) hBspace hCspace
  have hWords := WeightedGlobalArenaFinalBounds.words (r := r) maps τ cap M b K H drift scale n U
  have hdet := (Int.ofNat_le.mpr (hWords.1.trans HC.reporterWord)).trans hword
  have hchannel := (Int.ofNat_le.mpr (hWords.2.trans HC.reporterWord)).trans hword
  have hlocal := WeightedGlobalNativeCoverWitness.source_records_nonempty maps cap τ hcover
  refine {
    hM:=hM
    hr:=hr
    hF:=hF
    hN:=hN
    hnB:=hnB
    hnC:=hnC
    hw:=hw
    hd:=by omega
    hend:=hend
    counts:=hcounts
    Ccount:=hCc
    bankLo:=?_
    bankHi:=hbankEnd
    powersHi:=hprefixEnd
    records:=CC.records
    matrix:=hmatrix
    terms:=hterms
    localPositive:=?_
    geometry:=fun right=>WeightedGlobalArenaSourceArithmetic.geometry maps τ cap M b K H drift scale I n U hB hC HC hend right
    controls:=fun right=>WeightedGlobalArenaSourceArithmetic.controls maps τ cap M b K H drift scale I n U hB hC hweights HC hword hd6 right
    countCapacity:=CC
    weight:=?_
    channel:=hchannel
    detector:=hdet
    args:=hArgs }
  · rw [hprefix]
    unfold addr
    omega
  · intro right
    cases right
    · exact hlocal.1
    · exact hlocal.2
  · rw [hweight]
    unfold weight
    omega

end ThreeSum.WeightedGlobalArenaFinalGuardAllocation
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/


