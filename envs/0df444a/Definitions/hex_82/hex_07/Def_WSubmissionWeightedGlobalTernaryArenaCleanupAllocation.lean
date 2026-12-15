-- Prove2me | Definitions.hex_82.hex_07.Def_WSubmissionWeightedGlobalTernaryArenaCleanupAllocation
-- name    : WSubmissionWeightedGlobalTernaryArenaCleanupAllocation
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-14T23:11:39.053315+00:00
-- url     : https://prove2.me/theorems/8207b967-555b-5290-b425-bbc188723ba2
-- title:
--   W module Submission.Weighted.Global.TernaryArenaCleanupAllocation
-- statement:
--   Deterministic integer 3SUM in O(n^1.9202794081847461) word-RAM time: a single word-RAM program decides 3SUM on every instance, and for every kappa its running time is O(n^r) with r = 19202794081847461/10^16 on inputs of polynomial magnitude, for all sufficiently large word sizes. The internal threshold is 1920279408184742288378697551909589122/10^36, strictly below the stated rational. mvp593/math 3sum.
-- source:
--   mvp593/math 3sum/publish (Apache-2.0; Wang Jiong-han weighted cache, c0ldzy17/floration ternary construction, Wharton/Bojnal; benchmark Alman-Vassilevska Williams via Anthropic). Lean v4.33.1 native. Internal exponent 1920279408184742288378697551909589122/10^36; mission specialization at 19202794081847461/10^16 by norm_num.

import Definitions.hex_1e.hex_ae.Def_WSubmissionWeightedGlobalBank
import Definitions.hex_cd.hex_07.Def_WSubmissionWeightedGlobalTernaryArenaFinalGuardAllocation
import Definitions.hex_72.hex_6f.Def_WSubmissionWeightedGlobalTernaryArenaCleanupLayout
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
namespace ThreeSum.WeightedGlobalArenaCleanupAllocation
open Light WeightedGlobalArenaLayout WeightedGlobalArenaSourceSetup WeightedGlobalArenaPrefixFootprints
open WeightedGlobalCoverGoodMaps WeightedGlobalLocalParameters WeightedGlobalArenaAllocation TernaryExtensionEncoding
set_option maxHeartbeats 8000000
variable {p m F r J : ℕ} [Fact p.Prime]

theorem inputs {lim : Limits} {d M b K H drift scale n U : ℕ}
    (maps : Fin F→Weight m p) (τ cap : ℕ) (Alloc : Allocation maps τ cap M b K H drift scale)
    (I : Input) (aBase nA bBase cBase : ℕ)
    (Row : (TernarySignedReduction.Coordinate J→ZMod p)→ₗ[ZMod p] (Fin r→ZMod p))
    (A B C : ℕ→ℤ) (keysB keysC : ℕ→ℕ) (μ : ℕ→ℤ)
    (hok : (WeightedGlobalArenaAllocationResources.need Alloc n U).Ok lim I.free d)
    (hcap : I.capacity=capacity Alloc.D Alloc.E (n+U)) (hr : r≤Nat.clog M (n^2))
    (hnB : I.nB≤n) (hnC : I.nC≤n) (hn : n<2^(2*N m r))
    (hA : aBase+nA≤I.free) (hB : bBase+I.nB≤I.free) (hC : cBase+I.nC≤I.free)
    (hreadA : ∀i<nA,μ (aBase+i)=A i) (hreadB : ∀i<I.nB,μ (bBase+i)=B i)
    (hreadC : ∀i<I.nC,μ (cBase+i)=C i)
    (hreadKB : ∀i<I.nB,μ (addr I.free I.capacity 4+i)=(keysB i : ℤ))
    (hreadKC : ∀i<I.nC,μ (addr I.free I.capacity 5+i)=(keysC i : ℤ))
    (hkB : ∀i<I.nB,keysB i=coefficientCode (WeightedGlobalNativeRequesterCoverage.sourceLeft Row U b (B i)))
    (hkC : ∀i<I.nC,keysC i=coefficientCode (WeightedGlobalNativeRequesterCoverage.sourceRight Row U b (C i)))
    (habsA : ∀i<nA,|A i|≤(U : ℤ)) (habsB : ∀i<I.nB,|B i|≤(U : ℤ))
    (habsC : ∀i<I.nC,|C i|≤(U : ℤ))
    (hsortedB : ∀i j,i<j→j<I.nB→B i<B j)
    (hsortedC : ∀i j,i<j→j<I.nC→C i<C j) :
    LightWeightedGlobalPreparedPostSelection.Inputs
      (WeightedGlobalArenaCleanupLayout.layout I.free I.capacity aBase nA bBase I.nB cBase I.nC
        (p^r) (2*N m r)) lim d U (2*N m r) μ A B C keysB keysC := by
  have HC : Fits I.capacity (numbers maps τ cap M b K H drift scale n U r) := by
    rw [hcap]
    exact Alloc.fits n U r hr
  obtain ⟨hend,hword,hdepth,hw⟩ := WeightedGlobalArenaAllocationResources.ok Alloc hok
  rw [←hcap] at hend hword hdepth
  have hcounts : 4*n+2≤I.capacity := by
    have hh := HC.reporterCells
    dsimp only [numbers] at hh
    omega
  have hL : 2*N m r+1≤I.capacity := by
    have hh := HC.prefixCells
    have he : N m r=fixedLength m*r := by unfold N; ring
    rw [he]
    dsimp only [numbers] at hh
    omega
  have hW := WeightedGlobalArenaFinalBounds.cleanup_words (r := r) maps τ cap M b K H drift scale n U
  have hq : p^r≤I.capacity := by
    have hh := hW.2.1.trans HC.reporterWord
    omega
  have hwCleanup : (((I.nB+I.nC+2^(2*N m r+1)+16 : ℕ)) : ℤ)≤lim.word := by
    have hh : I.nB+I.nC+2^(2*N m r+1)+16≤
      (numbers maps τ cap M b K H drift scale n U r).reporterWord := by omega
    exact (Int.ofNat_le.mpr (hh.trans HC.reporterWord)).trans hword
  have score (a : ℕ) (ha : a≤n) : ((a*a+a+p^r+16 : ℕ) : ℤ)≤lim.word := by
    have hm := Nat.mul_le_mul ha ha
    have hh : a*a+a+p^r+16≤(numbers maps τ cap M b K H drift scale n U r).reporterWord := by omega
    exact (Int.ofNat_le.mpr (hh.trans HC.reporterWord)).trans hword
  apply WeightedGlobalArenaCleanupLayout.inputs μ A B C keysB keysC hw hend
    (hA.trans (by unfold addr; omega)) (hB.trans (by unfold addr; omega))
    (hC.trans (by unfold addr; omega)) (by omega) (by omega) (by omega) hq hL
    hwCleanup (score I.nB hnB) (score I.nC hnC) ?_ ?_ hreadKB hreadKC habsA habsB habsC
    hreadA hreadB hreadC ?_ hsortedB hsortedC (hnB.trans_lt hn) (hnC.trans_lt hn) (by omega)
  · intro i hi
    rw [hkB i hi]
    exact coefficientCode_lt _
  · intro i hi
    rw [hkC i hi]
    exact coefficientCode_lt _
  · exact (Int.ofNat_le.mpr (hW.2.2.trans HC.reporterWord)).trans hword

end ThreeSum.WeightedGlobalArenaCleanupAllocation
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/


