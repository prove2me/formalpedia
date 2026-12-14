-- Prove2me | Definitions.hex_d8.hex_18.Def_WSubmissionWeightedGlobalTernaryArenaFrontBounds
-- name    : WSubmissionWeightedGlobalTernaryArenaFrontBounds
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-14T20:23:06.610563+00:00
-- url     : https://prove2.me/theorems/d818055e-7314-533c-9461-5b2b25329338
-- title:
--   W module Submission.Weighted.Global.TernaryArenaFrontBounds
-- statement:
--   Deterministic integer 3SUM in O(n^1.9202794081847461) word-RAM time: a single word-RAM program decides 3SUM on every instance, and for every kappa its running time is O(n^r) with r = 19202794081847461/10^16 on inputs of polynomial magnitude, for all sufficiently large word sizes. The internal threshold is 1920279408184742288378697551909589122/10^36, strictly below the stated rational. mvp593/math 3sum.
-- source:
--   mvp593/math 3sum/publish (Apache-2.0; Wang Jiong-han weighted cache, c0ldzy17/floration ternary construction, Wharton/Bojnal; benchmark Alman-Vassilevska Williams via Anthropic). Lean v4.33.1 native. Internal exponent 1920279408184742288378697551909589122/10^36; mission specialization at 19202794081847461/10^16 by norm_num.

import Definitions.hex_1e.hex_ae.Def_WSubmissionWeightedGlobalBank
import Definitions.hex_cf.hex_a3.Def_WSubmissionWeightedGlobalTernaryArenaSourceBounds
import Definitions.hex_f0.hex_d7.Def_WSubmissionWeightedGlobalTernaryArenaCountReady
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
/-
Adapted from proof-factory/3sum-bound, commit
8af82141280754b0c46d3dacb926426265da6f99. Apache-2.0.
Global caller migration for weighted caches and the new rational type.
This source is a proof obligation until it has passed Lean checking.
-/

noncomputable section
namespace ThreeSum.WeightedGlobalArenaFrontBounds
open WeightedGlobalArenaPrefixFootprints WeightedGlobalArenaSourceSetup WeightedGlobalArenaSourceBounds
open WeightedGlobalCoverGoodMaps WeightedGlobalLocalParameters
set_option maxHeartbeats 6000000

variable {p m F r : ℕ} [Fact p.Prime]

theorem wanted_count (maps : Fin F→Weight m p) (τ : ℕ) (I : Input)
    (M b n U : ℕ) (hO : I.requesterCount≤n*2^(LightWeightedGlobalDimensions.J M b n U)) :
    (entries (r := r) maps τ I).length≤
      n*2^(LightWeightedGlobalDimensions.J M b n U)*(wantedWidth maps τ)^r := by
  unfold entries
  rw [TernaryWantedBatchIndex.entries_length_eq_count]
  refine (TernaryWantedBatchCount.count_le _ _ _ _ (wantedWidth maps τ) _ _ _ _ I.positions ?_ _).trans
    (Nat.mul_le_mul_right _ hO)
  intro x
  have hh := List.length_filter_le (fun i => (p : ℤ) ∣ x-(WeightedGlobalGoodOutputCatalog.raws maps τ).getD i 0)
    (List.range (WeightedGlobalGoodOutputCatalog.raws maps τ).length)
  exact hh.trans (by simp only [List.length_range]; unfold wantedWidth; omega)

theorem word_mono {N nb nb' G count count' R R' V V' : ℕ}
    (hb : nb≤nb') (hc : count≤count') (hr : R≤R') (hv : V≤V') :
    WeightedGlobalFrontendResources.word N nb G count R V≤
      WeightedGlobalFrontendResources.word N nb' G count' R' V' := by
  unfold WeightedGlobalFrontendResources.word WeightedGlobalFrontendResources.eulerBound
    WeightedGlobalFrontendResources.sourceZeta
  gcongr

theorem front_bounds (maps : Fin F→Weight m p) (τ cap M b K H drift scale : ℕ)
    (I : Input) (n U : ℕ) (hnB : I.nB≤n) (hnC : I.nC≤n)
    (hO : I.requesterCount≤n*2^(LightWeightedGlobalDimensions.J M b n U))
    (hweight : I.weightCap≤weight H (4^fixedLength m) U) :
    let A := numbers maps τ cap M b K H drift scale n U r
    F^r*nb m r≤A.sourceHistogram ∧
    F^r*((N m r+1)*nb m r)≤A.bankCells ∧
    3*(entries (r := r) maps τ I).length≤A.tensorCells ∧
    4*nb m r≤A.bankCells ∧ 2*N m r+1≤A.prefixCells ∧
    3^(N m r)≤A.prefixCells ∧
    2*N m r*3^(N m r)+N m r≤A.nearMetadata ∧
    WeightedGlobalFrontendResources.eulerBound (N m r) (valueCap (r := r) maps cap I)+3≤A.nearDivision ∧
    WeightedGlobalFrontendResources.word (N m r) (nb m r) (F^r)
      (entries (r := r) maps τ I).length (3^(N m r)) (valueCap (r := r) maps cap I)≤A.frontendWord := by
  have hb := WeightedGlobalArenaSourceBounds.bank_size m r
  have hc := wanted_count (r := r) maps τ I M b n U hO
  have hv := value_cap (r := r) maps cap I n U H hnB hnC hweight
  have hn : N m r=fixedLength m*r := by unfold N; ring
  have hpow : 4^(N m r)=(4^fixedLength m)^r := by rw [hn,pow_mul]
  have h3 : 3^(N m r)≤(4^fixedLength m)^r := by
    rw [←hpow]
    exact Nat.pow_le_pow_left (by decide) _
  have h3cells : 3*(entries (r := r) maps τ I).length≤
      n*2^(LightWeightedGlobalDimensions.J M b n U)*(wantedWidth maps τ)^r*
        (LightWeightedGlobalDimensions.J M b n U+2)^4 := by
    have hp : 3≤(LightWeightedGlobalDimensions.J M b n U+2)^4 := by
      have := Nat.pow_le_pow_left (show 2≤LightWeightedGlobalDimensions.J M b n U+2 by omega) 4
      norm_num at this
      omega
    nlinarith [Nat.mul_le_mul hc hp]
  have hmeta := Nat.add_le_add_right (Nat.mul_le_mul_left (2*N m r) h3) (N m r)
  have hdiv := Nat.mul_le_mul_left (2*(N m r+1)*(4^fixedLength m)^r) hv
  have hw := word_mono (N := N m r) (G := F^r) hb hc h3 hv
  dsimp only
  dsimp only [numbers]
  rw [hn] at hmeta hdiv hw h3 ⊢
  simp only [WeightedGlobalFrontendResources.eulerBound,WeightedGlobalFrontendResources.sourceZeta] at hdiv ⊢
  have hpowN : 4^(fixedLength m*r)=(4^fixedLength m)^r := pow_mul _ _ _
  simp only [hpowN]
  have hwordeq : WeightedGlobalFrontendResources.word (fixedLength m*r) ((4^fixedLength m)^r) (F^r)
      (n*2^(LightWeightedGlobalDimensions.J M b n U)*(wantedWidth maps τ)^r) ((4^fixedLength m)^r)
      ((2^fixedAlpha m 2)^r*weight H (4^fixedLength m) U*(2*n*(sourceWidth maps cap)^r+1))=
      (numbers maps τ cap M b K H drift scale n U r).frontendWord := by
    simp only [WeightedGlobalFrontendResources.word,WeightedGlobalFrontendResources.eulerBound,
      WeightedGlobalFrontendResources.sourceZeta,numbers,hpowN]
    rw [show 2^(2*(fixedLength m*r)+1)=2*(4^fixedLength m)^r by
      rw [pow_succ,show 2*(fixedLength m*r)=(2*fixedLength m)*r by ring,pow_mul]
      norm_num [pow_mul,mul_comm]]
    rw [show 4^(fixedLength m*r+1)=4*(4^fixedLength m)^r by rw [pow_succ,pow_mul]; ring]
    ring
  rw [hwordeq] at hw
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,hw⟩
  · nlinarith [Nat.mul_le_mul_left (F^r) hb]
  · nlinarith [Nat.mul_le_mul_left (F^r*(fixedLength m*r+1)) hb]
  · omega
  · omega
  · omega
  · omega
  · exact hmeta
  · nlinarith


theorem capacity {lim : Light.Limits} {d : ℕ}
    (maps : Fin F→Weight m p) (τ cap M b K H drift scale : ℕ)
    (I : Input) (n U : ℕ) (hnB : I.nB≤n) (hnC : I.nC≤n)
    (hO : I.requesterCount≤n*2^(LightWeightedGlobalDimensions.J M b n U))
    (hweight : I.weightCap≤weight H (4^fixedLength m) U)
    (HC : Fits I.capacity (numbers maps τ cap M b K H drift scale n U r))
    (hend : WeightedGlobalArenaLayout.finish I.free I.capacity≤lim.space)
    (hprefix : I.prefixFree=WeightedGlobalArenaLayout.addr I.free I.capacity 13)
    (hw : (I.capacity : ℤ)≤lim.word) (hd : d+I.capacity≤lim.depth)
    (htime : WeightedGlobalArenaCountReady.queryTime (m := m) (r := r) I
      (valueCap (r := r) maps cap I)≤I.queryTime) :
    WeightedGlobalArenaCountReady.Capacity (lim := lim) (d := d) (r := r) maps τ cap I := by
  obtain ⟨hhist,hstage,hrecords,hmeta,hpowers,hrows,hnear,hdiv,hword⟩ :=
    front_bounds (r := r) maps τ cap M b K H drift scale I n U hnB hnC hO hweight
  have hpow : (4^fixedLength m)^r≤I.capacity := by
    have h := HC.prefixCells
    dsimp [numbers] at h
    omega
  have hb := (WeightedGlobalArenaSourceBounds.bank_size m r).trans hpow
  refine {
    endSpace:=hend
    prefixBank:=?_
    bankValues:=hhist.trans HC.sourceHistogram
    stages:=hstage.trans HC.bankCells
    records:=hrecords.trans HC.tensorCells
    metadata:=hmeta.trans HC.bankCells
    powers:=hpowers.trans HC.prefixCells
    nearRows:=hrows.trans HC.prefixCells
    nearMetadata:=hnear.trans HC.nearMetadata
    division:=hdiv.trans HC.nearDivision
    word:=(Int.ofNat_le.mpr (hword.trans HC.frontendWord)).trans hw
    depth:=?_
    time:=htime }
  · rw [hprefix]
    exact WeightedGlobalArenaLayout.before (by decide) hb
  · have h := HC.depth
    have hN : N m r=fixedLength m*r := by unfold N; ring
    dsimp [numbers] at h
    rw [hN]
    omega

end ThreeSum.WeightedGlobalArenaFrontBounds
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/


