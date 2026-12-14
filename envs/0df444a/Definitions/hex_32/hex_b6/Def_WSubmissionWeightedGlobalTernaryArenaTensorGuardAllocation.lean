-- Prove2me | Definitions.hex_32.hex_b6.Def_WSubmissionWeightedGlobalTernaryArenaTensorGuardAllocation
-- name    : WSubmissionWeightedGlobalTernaryArenaTensorGuardAllocation
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-14T22:33:53.957268+00:00
-- url     : https://prove2.me/theorems/32b6c6d2-612f-5ee9-8387-e734414fff1f
-- title:
--   W module Submission.Weighted.Global.TernaryArenaTensorGuardAllocation
-- statement:
--   Deterministic integer 3SUM in O(n^1.9202794081847461) word-RAM time: a single word-RAM program decides 3SUM on every instance, and for every kappa its running time is O(n^r) with r = 19202794081847461/10^16 on inputs of polynomial magnitude, for all sufficiently large word sizes. The internal threshold is 1920279408184742288378697551909589122/10^36, strictly below the stated rational. mvp593/math 3sum.
-- source:
--   mvp593/math 3sum/publish (Apache-2.0; Wang Jiong-han weighted cache, c0ldzy17/floration ternary construction, Wharton/Bojnal; benchmark Alman-Vassilevska Williams via Anthropic). Lean v4.33.1 native. Internal exponent 1920279408184742288378697551909589122/10^36; mission specialization at 19202794081847461/10^16 by norm_num.

import Definitions.hex_1e.hex_ae.Def_WSubmissionWeightedGlobalBank
import Definitions.hex_cb.hex_41.Def_WSubmissionWeightedGlobalTernaryArenaAllocationResources
import Definitions.hex_85.hex_6e.Def_WSubmissionWeightedGlobalTernaryArenaSourceArithmetic
import Definitions.hex_f4.hex_18.Def_WSubmissionWeightedGlobalTernaryArenaTensorBounds
import Definitions.hex_5d.hex_aa.Def_WSubmissionWeightedGlobalTernaryArenaPrimitiveBounds
import Definitions.hex_b7.hex_62.Def_WSubmissionWeightedGlobalTernaryArenaQueryTime
import Definitions.hex_9d.hex_be.Def_WSubmissionWeightedGlobalTernaryArenaCandidateGuard
import Definitions.hex_8f.hex_04.Def_WSubmissionWeightedGlobalTernaryPrefixPreparedHeader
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
namespace ThreeSum.WeightedGlobalArenaTensorGuardAllocation
open Light TernaryJointType WeightedGlobalLocalParameters WeightedGlobalCoverGoodMaps
open WeightedGlobalArenaSourceSetup WeightedGlobalNativeCompleteFrontend WeightedGlobalArenaLayout
open WeightedGlobalArenaPrefixFootprints WeightedGlobalArenaAllocation
open LightWeightedGlobalSeedScoreFactory WeightedGlobalArenaSeedCandidate
variable {p m F r : ℕ} [Fact p.Prime]
set_option maxHeartbeats 10000000
set_option maxRecDepth 24000

theorem prefix_cells (maps : Fin F→Weight m p) (τ cap M b K H drift scale n U r : ℕ) :
    4^(N m r)+(2*N m r+1)≤(numbers maps τ cap M b K H drift scale n U r).prefixCells := by
  have hn : N m r=fixedLength m*r := by unfold N; ring
  rw [hn,pow_mul]
  dsimp only [numbers]
  generalize (4^fixedLength m)^r=q
  generalize (F+1)^r=f
  omega

/-- The actual emitted header supplies every immutable host field. Its one
varying count cell is written later by the real SeedScore program. -/
theorem header_read (maps : Fin F→Weight m p) (τ cap : ℕ)
    (Q : WeightedGlobalGoodOutputCatalog.Output m) (I : Input) (A : Inputs) (seed : ℕ)
    (D : Data (config p r I A seed)) (μ : ℕ→ℤ) (ret : ℤ) (hr : 0<r)
    (hs : Seg μ (addr I.free I.capacity 1)
      (WeightedGlobalArenaHeaderAgreement.emittedHeader I p m F (r-1) Q ret)) :
    ∀i<106,i≠104→ μ (addr I.free I.capacity 1+i)=
      (setup (r := r) maps τ cap Q (sourceInput I A seed D)).argv.getD i 0 := by
  have hh := WeightedGlobalPrefixPreparedHeader.count_header (sourceInput I A seed D) (r-1) maps τ cap Q ret hs
  have he : r-1+1=r := by omega
  rw [he] at hh
  have hlen : (setup (r := r) maps τ cap Q (sourceInput I A seed D)).argv.length=106 := rfl
  intro i hi hne
  have hii : i<(setup (r := r) maps τ cap Q (sourceInput I A seed D)).argv.length := by simpa only [hlen] using hi
  have hc := hh i hii
  rw [Function.update_of_ne (by dsimp only [sourceInput]; omega)] at hc
  rw [List.getD_eq_getElem _ _ hii]
  exact hc

/-- A single fixed polynomial hardware need supplies all numeric fields
of the concrete tensor guard. The other inputs are literal physical reads
from the original-array/backend and prefix-preparation executions. -/
theorem tensor {lim : Limits} {depth K H M b drift scale n U seed tagBound : ℕ}
    (maps : Fin F→Weight m p) (τ cap : ℕ) (Q : WeightedGlobalGoodOutputCatalog.Output m)
    (Alloc : Allocation maps τ cap M b K H drift scale)
    (I : Input) (A : Inputs) (D : Data (config p r I A seed)) (μ : ℕ→ℤ) (L R : ℕ→ℕ→ℤ)
    (hok : (WeightedGlobalArenaAllocationResources.need Alloc n U).Ok lim I.free depth)
    (hcap : I.capacity=capacity Alloc.D Alloc.E (n+U))
    (hr : r≤Nat.clog M (n^2)) (hJ : A.J=LightWeightedGlobalDimensions.J M b n U)
    (hnB : I.nB≤n) (hnC : I.nC≤n)
    (hO : I.requesterCount≤n*2^(LightWeightedGlobalDimensions.J M b n U))
    (hweight : I.weightCap≤weight H (4^fixedLength m) U)
    (htag : tagBound≤2*(4^fixedLength m)+1) (hweightLower : tagBound^2≤I.weightCap)
    (hprefix : I.prefixFree=addr I.free I.capacity 13)
    (hfamily : 1<F) (hN : 0<N m r)
    (hlocal : ∀right, 0<(localRecords maps cap right).length)
    (htime : WeightedGlobalArenaCountReady.queryTime (m := m) (r := r) I (valueCap (r := r) maps cap I)≤I.queryTime)
    (hcodes : Seg μ I.prefixFree ((bankCodes m r).map (fun c => (c : ℤ))))
    (hpowers : LightSubsetAddress.Powers μ (I.prefixFree+4^(N m r)) (2*N m r))
    (ret : ℤ)
    (hheader : Seg μ (addr I.free I.capacity 1)
      (WeightedGlobalArenaHeaderAgreement.emittedHeader I p m F (r-1) Q ret))
    (leftEnd : A.leftTagged+I.nB*(A.J+2)≤addr I.free I.capacity 1)
    (rightEnd : A.rightTagged+I.nC*(A.J+2)≤addr I.free I.capacity 1)
    (leftRead : ∀i<I.nB,∀j<A.J+2, μ (A.leftTagged+i*(A.J+2)+TernarySignedLayout.offset A.J j)=L i j)
    (rightRead : ∀i<I.nC,∀j<A.J+2, μ (A.rightTagged+i*(A.J+2)+TernarySignedLayout.offset A.J j)=R i j)
    (leftBound : ∀i<I.nB,∀j<A.J+2, |L i j|≤(tagBound : ℤ))
    (rightBound : ∀i<I.nC,∀j<A.J+2, |R i j|≤(tagBound : ℤ)) :
    WeightedGlobalArenaSeedScoreReady.TensorGuard (lim := lim) (depth := depth) (K := K) (U := tagBound)
      maps τ cap Q I A D μ L R := by
  let I' := sourceInput I A seed D
  have HC : Fits I.capacity (numbers maps τ cap M b K H drift scale n U r) := by
    rw [hcap]
    exact Alloc.fits n U r hr
  obtain ⟨hend,hword,hdepth,hw⟩ := WeightedGlobalArenaAllocationResources.ok Alloc hok
  rw [←hcap] at hend hword hdepth
  have hd : depth+4+I.capacity≤lim.depth := by omega
  have hC := Alloc.constants n U
  rw [←hcap] at hC
  have hn : n≤I.capacity := by omega
  have hspace := WeightedGlobalArenaTensorBounds.spatial (r := r) maps τ cap M b K H drift scale I' n U hO HC
  have hcPrefix := (prefix_cells maps τ cap M b K H drift scale n U r).trans HC.prefixCells
  have hprefixEnd : I.prefixFree+4^(N m r)+(2*N m r+1)≤addr I.free I.capacity 16 := by
    rw [hprefix]
    simpa only [Nat.add_assoc] using (before (i := 13) (j := 16) (by decide) hcPrefix)
  have hheadPrefix : addr I.free I.capacity 1+106≤I.prefixFree := by
    rw [hprefix]
    exact before (by decide) hspace.1
  have hpositive : 0<r := by
    dsimp [N] at hN
    by_contra hn
    have hz : r=0 := by omega
    simpa only [hz,Nat.zero_mul,lt_self_iff_false] using hN
  have hwTensor := WeightedGlobalArenaTensorBounds.word_bound (r := r) maps τ cap M b K H drift scale
    Q I' n U tagBound hnB hnC hO hweight htag
  have hsum := (WeightedGlobalArenaTensorBounds.tensor_words_le_total maps τ cap M b K H drift scale n U r).trans
    (Alloc.total_le n U r hr)
  have wordTensor : (WeightedGlobalTensorWordResources.word K A.J
      (entries (r := r) maps τ I').length (WeightedGlobalNativeMomentBounds.scoreBound (setup (r := r) maps τ cap Q I')) tagBound : ℤ)≤lim.word := by
    rw [hJ]
    exact (Int.ofNat_le.mpr (hwTensor.trans (by simpa only [hcap] using hsum))).trans hword
  refine {
    family:=hfamily
    dimension:=hN
    wordSpace:=hw
    capacity:=WeightedGlobalArenaFrontBounds.capacity maps τ cap M b K H drift scale I' n U hnB hnC hO hweight HC hend hprefix hword hd htime
    nB:=hnB.trans hn
    nC:=hnC.trans hn
    prefixEnd:=hprefixEnd
    headerBeforePrefix:=hheadPrefix
    localNonempty:=hlocal
    geometry:=WeightedGlobalArenaSourceArithmetic.geometry maps τ cap M b K H drift scale I' n U hnB hnC HC hend
    controls:=WeightedGlobalArenaSourceArithmetic.controls maps τ cap M b K H drift scale I' n U hnB hnC hweight HC hword hd
    codes:=hcodes
    powers:=hpowers
    header:=header_read maps τ cap Q I A seed D μ ret hpositive hheader
    leftEnd:=leftEnd
    rightEnd:=rightEnd
    leftRead:=leftRead
    rightRead:=rightRead
    leftBound:=leftBound
    rightBound:=rightBound
    weightCap:=hweightLower
    headerCells:=hspace.1
    tensorCells:=by
      have hh := hspace.2.2.2.2
      change (entries (r := r) maps τ (sourceInput I A seed D)).length*
        (LightWeightedGlobalDimensions.J M b n U+2)^4≤I.capacity at hh
      rw [hJ]
      exact hh
    quadCells:=hspace.2.1
    powersCells:=hspace.2.2.1
    columnCells:=hspace.2.2.2.1
    tensorWord:=wordTensor }

/-- Numeric hardware form usable at nested controller depths inside the fixed reserve. -/
theorem tensor_hardware {lim : Limits} {depth K H M b drift scale n U seed tagBound : ℕ}
    (maps : Fin F→Weight m p) (τ cap : ℕ) (Q : WeightedGlobalGoodOutputCatalog.Output m)
    (Alloc : Allocation maps τ cap M b K H drift scale)
    (I : Input) (A : Inputs) (D : Data (config p r I A seed)) (μ : ℕ→ℤ) (L R : ℕ→ℕ→ℤ)
    (hend : finish I.free I.capacity≤lim.space)
    (hword : (I.capacity : ℤ)≤lim.word)
    (hdepth : depth+4+I.capacity≤lim.depth) (hw : (lim.space : ℤ)≤lim.word)
    (hcap : I.capacity=capacity Alloc.D Alloc.E (n+U))
    (hr : r≤Nat.clog M (n^2)) (hJ : A.J=LightWeightedGlobalDimensions.J M b n U)
    (hnB : I.nB≤n) (hnC : I.nC≤n)
    (hO : I.requesterCount≤n*2^(LightWeightedGlobalDimensions.J M b n U))
    (hweight : I.weightCap≤weight H (4^fixedLength m) U)
    (htag : tagBound≤2*(4^fixedLength m)+1) (hweightLower : tagBound^2≤I.weightCap)
    (hprefix : I.prefixFree=addr I.free I.capacity 13)
    (hfamily : 1<F) (hN : 0<N m r)
    (hlocal : ∀right, 0<(localRecords maps cap right).length)
    (htime : WeightedGlobalArenaCountReady.queryTime (m := m) (r := r) I (valueCap (r := r) maps cap I)≤I.queryTime)
    (hcodes : Seg μ I.prefixFree ((bankCodes m r).map (fun c => (c : ℤ))))
    (hpowers : LightSubsetAddress.Powers μ (I.prefixFree+4^(N m r)) (2*N m r))
    (ret : ℤ)
    (hheader : Seg μ (addr I.free I.capacity 1)
      (WeightedGlobalArenaHeaderAgreement.emittedHeader I p m F (r-1) Q ret))
    (leftEnd : A.leftTagged+I.nB*(A.J+2)≤addr I.free I.capacity 1)
    (rightEnd : A.rightTagged+I.nC*(A.J+2)≤addr I.free I.capacity 1)
    (leftRead : ∀i<I.nB,∀j<A.J+2, μ (A.leftTagged+i*(A.J+2)+TernarySignedLayout.offset A.J j)=L i j)
    (rightRead : ∀i<I.nC,∀j<A.J+2, μ (A.rightTagged+i*(A.J+2)+TernarySignedLayout.offset A.J j)=R i j)
    (leftBound : ∀i<I.nB,∀j<A.J+2, |L i j|≤(tagBound : ℤ))
    (rightBound : ∀i<I.nC,∀j<A.J+2, |R i j|≤(tagBound : ℤ)) :
    WeightedGlobalArenaSeedScoreReady.TensorGuard (lim := lim) (depth := depth) (K := K) (U := tagBound)
      maps τ cap Q I A D μ L R := by
  let I' := sourceInput I A seed D
  have HC : Fits I.capacity (numbers maps τ cap M b K H drift scale n U r) := by
    rw [hcap]
    exact Alloc.fits n U r hr
  have hd : depth+4+I.capacity≤lim.depth := hdepth
  have hC := Alloc.constants n U
  rw [←hcap] at hC
  have hn : n≤I.capacity := by omega
  have hspace := WeightedGlobalArenaTensorBounds.spatial (r := r) maps τ cap M b K H drift scale I' n U hO HC
  have hcPrefix := (prefix_cells maps τ cap M b K H drift scale n U r).trans HC.prefixCells
  have hprefixEnd : I.prefixFree+4^(N m r)+(2*N m r+1)≤addr I.free I.capacity 16 := by
    rw [hprefix]
    simpa only [Nat.add_assoc] using (before (i := 13) (j := 16) (by decide) hcPrefix)
  have hheadPrefix : addr I.free I.capacity 1+106≤I.prefixFree := by
    rw [hprefix]
    exact before (by decide) hspace.1
  have hpositive : 0<r := by
    dsimp [N] at hN
    by_contra hn
    have hz : r=0 := by omega
    simpa only [hz,Nat.zero_mul,lt_self_iff_false] using hN
  have hwTensor := WeightedGlobalArenaTensorBounds.word_bound (r := r) maps τ cap M b K H drift scale
    Q I' n U tagBound hnB hnC hO hweight htag
  have hsum := (WeightedGlobalArenaTensorBounds.tensor_words_le_total maps τ cap M b K H drift scale n U r).trans
    (Alloc.total_le n U r hr)
  have wordTensor : (WeightedGlobalTensorWordResources.word K A.J
      (entries (r := r) maps τ I').length (WeightedGlobalNativeMomentBounds.scoreBound (setup (r := r) maps τ cap Q I')) tagBound : ℤ)≤lim.word := by
    rw [hJ]
    exact (Int.ofNat_le.mpr (hwTensor.trans (by simpa only [hcap] using hsum))).trans hword
  refine {
    family:=hfamily
    dimension:=hN
    wordSpace:=hw
    capacity:=WeightedGlobalArenaFrontBounds.capacity maps τ cap M b K H drift scale I' n U hnB hnC hO hweight HC hend hprefix hword hd htime
    nB:=hnB.trans hn
    nC:=hnC.trans hn
    prefixEnd:=hprefixEnd
    headerBeforePrefix:=hheadPrefix
    localNonempty:=hlocal
    geometry:=WeightedGlobalArenaSourceArithmetic.geometry maps τ cap M b K H drift scale I' n U hnB hnC HC hend
    controls:=WeightedGlobalArenaSourceArithmetic.controls maps τ cap M b K H drift scale I' n U hnB hnC hweight HC hword hd
    codes:=hcodes
    powers:=hpowers
    header:=header_read maps τ cap Q I A seed D μ ret hpositive hheader
    leftEnd:=leftEnd
    rightEnd:=rightEnd
    leftRead:=leftRead
    rightRead:=rightRead
    leftBound:=leftBound
    rightBound:=rightBound
    weightCap:=hweightLower
    headerCells:=hspace.1
    tensorCells:=by
      have hh := hspace.2.2.2.2
      change (entries (r := r) maps τ (sourceInput I A seed D)).length*
        (LightWeightedGlobalDimensions.J M b n U+2)^4≤I.capacity at hh
      rw [hJ]
      exact hh
    quadCells:=hspace.2.1
    powersCells:=hspace.2.2.1
    columnCells:=hspace.2.2.2.1
    tensorWord:=wordTensor }

end ThreeSum.WeightedGlobalArenaTensorGuardAllocation
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/


