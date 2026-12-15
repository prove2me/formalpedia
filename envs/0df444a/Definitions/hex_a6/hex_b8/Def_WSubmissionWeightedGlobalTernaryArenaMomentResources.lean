-- Prove2me | Definitions.hex_a6.hex_b8.Def_WSubmissionWeightedGlobalTernaryArenaMomentResources
-- name    : WSubmissionWeightedGlobalTernaryArenaMomentResources
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-14T22:59:18.348887+00:00
-- url     : https://prove2.me/theorems/a6b8041b-2118-5350-bf73-e3fad57b6956
-- title:
--   W module Submission.Weighted.Global.TernaryArenaMomentResources
-- statement:
--   Deterministic integer 3SUM in O(n^1.9202794081847461) word-RAM time: a single word-RAM program decides 3SUM on every instance, and for every kappa its running time is O(n^r) with r = 19202794081847461/10^16 on inputs of polynomial magnitude, for all sufficiently large word sizes. The internal threshold is 1920279408184742288378697551909589122/10^36, strictly below the stated rational. mvp593/math 3sum.
-- source:
--   mvp593/math 3sum/publish (Apache-2.0; Wang Jiong-han weighted cache, c0ldzy17/floration ternary construction, Wharton/Bojnal; benchmark Alman-Vassilevska Williams via Anthropic). Lean v4.33.1 native. Internal exponent 1920279408184742288378697551909589122/10^36; mission specialization at 19202794081847461/10^16 by norm_num.

import Definitions.hex_1e.hex_ae.Def_WSubmissionWeightedGlobalBank
import Definitions.hex_0b.hex_bb.Def_WSubmissionWeightedGlobalTernaryArenaPairMass
import Definitions.hex_6c.hex_f8.Def_WSubmissionWeightedGlobalTernaryArenaReporterBounds
import Definitions.hex_10.hex_8c.Def_WSubmissionWeightedGlobalTernaryArenaSourceCertificate
import Definitions.hex_e3.hex_91.Def_WSubmissionWeightedGlobalTernaryArenaQueryModel
import Definitions.hex_ba.hex_ac.Def_WSubmissionThreeSumApspLangTactics
import Definitions.hex_6a.hex_7b.Def_WSubmissionThreeSumApspLangRegions
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
/-
Adapted from proof-factory/3sum-bound, commit
8af82141280754b0c46d3dacb926426265da6f99. Apache-2.0.
Global caller migration for weighted caches and the new rational type.
This source is a proof obligation until it has passed Lean checking.
-/

/-! Reporting resources specialized to the actual canonical source setup.
The remaining seed input consists solely of source/count readiness guards;
the executed signed-channel initializers supply all weight-array reads. -/
noncomputable section
namespace ThreeSum.WeightedGlobalArenaMomentResources
open Light WeightedGlobalArenaLayout WeightedGlobalArenaSourceSetup WeightedGlobalArenaPairMass
open WeightedGlobalCoverGoodMaps WeightedGlobalLocalParameters WeightedGlobalNativeMomentBounds
open WeightedGlobalMomentWeightBounds
variable {p m F r : ℕ} [Fact p.Prime]

def detectorNeed (maps : Fin F→Weight m p) (cap M H n U : ℕ) : Need :=
  WeightedGlobalMomentDetectorResources.need (envelope maps cap M n) U H
def channelNeed (maps : Fin F→Weight m p) (cap M H n U : ℕ) : Need :=
  WeightedGlobalMomentChannelResources.need (envelope maps cap M n) U (2*H)

theorem detector_polyNeed (maps : Fin F→Weight m p) (cap M H : ℕ) :
    PolyNeed (detectorNeed maps cap M H) :=
  WeightedGlobalMomentDetectorResources.polyNeed (envelope_powerBound maps cap M) H

theorem channel_polyNeed (maps : Fin F→Weight m p) (cap M H : ℕ) :
    PolyNeed (channelNeed maps cap M H) :=
  WeightedGlobalMomentChannelResources.polyNeed (envelope_powerBound maps cap M) (2*H)

theorem source_homogeneous (maps : Fin F→Weight m p) (cap : ℕ) (I : Input) (right : Bool) :
    ∀ pair∈(source (r := r) maps cap I right).records,
      WeightedGlobalBank.rank ((WeightedBankCanonical.enumeration (N m r) (cut m r)).word
        ((source (r := r) maps cap I right).key pair.2))=r*alphaRank m := by
  intro pair hp
  have hi := (TernarySourceHostModel.mem_records _ _ _ _ _ _).mp hp
  exact WeightedGlobalArenaSourceCertificate.source_rank maps cap I right pair.2 hi.2.1

theorem weight_bounds (maps : Fin F→Weight m p) (τ cap : ℕ)
    (Q : WeightedGlobalGoodOutputCatalog.Output m) (I : Input) (B C : ℕ→ℤ) (U K : ℕ)
    (hB : ∀ i<I.nB, |B i|≤(U : ℤ)) (hC : ∀ i<I.nC, |C i|≤(U : ℤ))
    (hcap : leftBound U K≤I.weightCap) :
    ∀ k<K+1, ∀ j≤k,
      (∀ i<(setup (r := r) maps τ cap Q I).left.NL,
        |LightWeightedGlobalMomentChannelFactory.leftWeights k j B i|≤
          ((setup (r := r) maps τ cap Q I).left.weightU : ℤ)) ∧
      (∀ i<(setup (r := r) maps τ cap Q I).right.NL,
        |LightWeightedGlobalMomentChannelFactory.rightWeights k j C i|≤
          ((setup (r := r) maps τ cap Q I).right.weightU : ℤ)) := by
  intro k hk j hj
  have hright : rightBound U K≤I.weightCap := by
    apply le_trans _ hcap
    unfold leftBound rightBound
    exact Nat.le_mul_of_pos_left _ (by positivity)
  constructor
  · intro i hi
    exact (left_bound (B i) (hB i hi) (by omega) hj).trans (Int.ofNat_le.mpr hcap)
  · intro i hi
    exact (right_bound (C i) (hC i hi) (by omega)).trans (Int.ofNat_le.mpr hright)

theorem resources {lim : Limits} {d originalB originalC M n U H : ℕ}
    (maps : Fin F→Weight m p) (τ cap : ℕ) (Q : WeightedGlobalGoodOutputCatalog.Output m)
    (I : Input) (μ : ℕ→ℤ) (B C : ℕ→ℤ)
    (hM : 1<M) (hr : r≤Nat.clog M (n^2)) (hnB : I.nB≤n) (hnC : I.nC≤n)
    (hseed : ∀ k<2*H+1, ∀ j≤k,
      WeightedSourceCountExecutionFactory.Seed (setup (r := r) maps τ cap Q I) lim (d+2)
        (addr I.free I.capacity 28) μ
        (LightWeightedGlobalMomentChannelFactory.leftWeights k j B)
        (LightWeightedGlobalMomentChannelFactory.rightWeights k j C))
    (hw : (lim.space : ℤ)≤lim.word) (hd : d+2<lim.depth)
    (hend : finish I.free I.capacity≤lim.space)
    (hnBl : I.nB≤I.capacity) (hnCl : I.nC≤I.capacity)
    (hcount : (2*H+1)*(entries (r := r) maps τ I).length≤I.capacity)
    (hrecords : 3*(entries (r := r) maps τ I).length≤I.capacity)
    (hbank : I.prefixFree+nb m r≤addr I.free I.capacity 25)
    (hpowers : I.prefixFree+4^(N m r)+(2*N m r+1)≤addr I.free I.capacity 25)
    (hBspace : originalB+I.nB≤addr I.free I.capacity 25)
    (hCspace : originalC+I.nC≤addr I.free I.capacity 25)
    (hB : ∀ i<I.nB, μ (originalB+i)=B i)
    (hC : ∀ i<I.nC, μ (originalC+i)=C i)
    (hBabs : ∀ i<I.nB, |B i|≤(U : ℤ)) (hCabs : ∀ i<I.nC, |C i|≤(U : ℤ))
    (hchannelWord : ((channelNeed maps cap M H n U).word : ℤ)≤lim.word)
    (hargs : ∀ z∈LightWeightedGlobalMomentChannelFactory.args (setup (r := r) maps τ cap Q I)
      originalB originalC (addr I.free I.capacity 25), |z|≤lim.word) :
    LightWeightedGlobalCertifiedMomentDriver.Resources (setup (r := r) maps τ cap Q I) lim d
      originalB originalC (addr I.free I.capacity 25) (2*H+1)
      (r*alphaRank m) (r*alphaRank m) U
      (WeightedGlobalMomentChannelResources.scoreBound (envelope maps cap M n) U (2*H)) μ B C := by
  have hpair := pairMass_le maps τ cap Q I M n hM hr hnB hnC
  have hwords := WeightedGlobalArenaReporterBounds.channel_words lim (envelope maps cap M n) U (2*H) hchannelWord
  have hc : (entries (r := r) maps τ I).length≤I.capacity := by nlinarith only [hcount]
  refine {
    hseed:=hseed
    himmutable:=?_
    hw:=hw
    hd:=hd
    hBspace:=hBspace
    hCspace:=hCspace
    hwindow:=before (by decide) hcount
    hleft:=before (by decide) hnBl
    hright:=region_space (by decide) hnCl hend
    houtBefore:=before (len := 0) (by decide) (by omega)
    hout:=region_space (by decide) hc hend
    hleftSpace:=region_space (len := 0) (by decide) (by omega) hend
    hB:=hB
    hC:=hC
    hBabs:=hBabs
    hCabs:=hCabs
    hscore:=?_
    hleftWord:=hwords.1
    hrightWord:=hwords.2.1
    haddWord:=hwords.2.2.1
    htermsWord:=hwords.2.2.2
    hargsWord:=hargs
    hleftHom:=source_homogeneous maps cap I false
    hrightHom:=source_homogeneous maps cap I true
    hQ:=?_ }
  · exact {
      leftInput:=before (by decide) hnBl
      leftCodes:=hbank
      leftPowers:=hpowers
      rightInput:=before (by decide) hnCl
      rightCodes:=hbank
      rightPowers:=hpowers
      frontCodes:=hbank
      frontRecords:=before (by decide) hrecords }
  · intro k hk j hj i hi
    exact WeightedGlobalMomentChannelResources.score_abs_le _ B C hpair hBabs hCabs (by omega) hj i
  · intro i hi
    exact WeightedGlobalArenaQueryModel.setup_rank hi

end ThreeSum.WeightedGlobalArenaMomentResources
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/


