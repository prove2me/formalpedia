-- Prove2me | Definitions.hex_f0.hex_d7.Def_WSubmissionWeightedGlobalTernaryArenaCountReady
-- name    : WSubmissionWeightedGlobalTernaryArenaCountReady
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-14T19:33:45.254884+00:00
-- url     : https://prove2.me/theorems/f0d7f9db-b18e-5435-963d-ce005e137027
-- title:
--   W module Submission.Weighted.Global.TernaryArenaCountReady
-- statement:
--   Deterministic integer 3SUM in O(n^1.9202794081847461) word-RAM time: a single word-RAM program decides 3SUM on every instance, and for every kappa its running time is O(n^r) with r = 19202794081847461/10^16 on inputs of polynomial magnitude, for all sufficiently large word sizes. The internal threshold is 1920279408184742288378697551909589122/10^36, strictly below the stated rational. mvp593/math 3sum.
-- source:
--   mvp593/math 3sum/publish (Apache-2.0; Wang Jiong-han weighted cache, c0ldzy17/floration ternary construction, Wharton/Bojnal; benchmark Alman-Vassilevska Williams via Anthropic). Lean v4.33.1 native. Internal exponent 1920279408184742288378697551909589122/10^36; mission specialization at 19202794081847461/10^16 by norm_num.

import Definitions.hex_1e.hex_ae.Def_WSubmissionWeightedGlobalBank
import Definitions.hex_a0.hex_12.Def_WSubmissionWeightedGlobalTernaryArenaSourceValues
import Definitions.hex_e3.hex_91.Def_WSubmissionWeightedGlobalTernaryArenaQueryModel
import Definitions.hex_fb.hex_56.Def_WSubmissionWeightedGlobalCountFrontendBudget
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
namespace ThreeSum.WeightedGlobalArenaCountReady
open Light TernaryJointType WeightedGlobalLocalParameters WeightedGlobalCoverGoodMaps
open WeightedGlobalArenaSourceSetup WeightedGlobalNativeCompleteFrontend WeightedGlobalArenaLayout
open WeightedGlobalBank TernaryCodeSemantics LightWeightedNearPair
set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
attribute [local instance] Classical.propDecidable
variable {p m F r : ℕ} [Fact p.Prime]

/-- A proof-only maximum over the fixed homogeneous output type. It is never
passed to the program as a table or used as advice. -/
def queryTime (I : Input) (V : ℕ) : ℕ :=
  ((Finset.univ : Finset (TritWord (N m r))).filter
    (fun Q => HasType Q (fun d => r*fixedPi m d))).sup
    (fun Q => LightWeightedPreparedWanted.time
      (nearConfig (m := m) (r := r) I false V) (nearConfig (m := m) (r := r) I true V) Q)

structure Capacity {lim : Limits} {d : ℕ} (maps : Fin F→Weight m p) (τ cap : ℕ) (I : Input) : Prop where
  endSpace : finish I.free I.capacity≤lim.space
  prefixBank : I.prefixFree+nb m r≤addr I.free I.capacity 48
  bankValues : F^r*nb m r≤I.capacity
  stages : F^r*((N m r+1)*nb m r)≤I.capacity
  records : 3*(entries (r := r) maps τ I).length≤I.capacity
  metadata : 4*nb m r≤I.capacity
  powers : 2*N m r+1≤I.capacity
  nearRows : 3^(N m r)≤I.capacity
  nearMetadata : 2*N m r*3^(N m r)+N m r≤I.capacity
  division : WeightedGlobalFrontendResources.eulerBound (N m r) (valueCap (r := r) maps cap I)+3≤I.capacity
  word : (WeightedGlobalFrontendResources.word (N m r) (nb m r) (F^r)
    (entries (r := r) maps τ I).length (3^(N m r)) (valueCap (r := r) maps cap I) : ℤ)≤lim.word
  depth : d+5*N m r+16≤lim.depth
  time : queryTime (m := m) (r := r) I (valueCap (r := r) maps cap I)≤I.queryTime

theorem four_pow (n : ℕ) : 4^n=2^(2*n) := by rw [Nat.pow_mul]

theorem bank_size (hN : 0<N m r) : nb m r<2^(2*N m r) := by
  unfold nb bankCodes
  rw [WeightedBankEnumeration.codes_length_eq_bank_card,←four_pow]
  exact (WeightedGlobalBank.bank_card_le _ _).trans_lt (Nat.pow_lt_pow_left (by decide) (by omega))

theorem bank_pos : 0<nb m r := by
  unfold nb bankCodes
  rw [WeightedBankEnumeration.codes_length_eq_bank_card]
  apply Finset.card_pos.mpr
  refine ⟨fun _ => 0,?_⟩
  simp [WeightedGlobalBank.mem_bank,WeightedGlobalBank.cacheCost,WeightedBankEnumeration.cacheCost,WeightedCache.cost]

theorem rows_le (Q : TritWord (N m r)) :
    LightWeightedPreparedWanted.rows Q (cut m r)≤3^(N m r) := by
  unfold LightWeightedPreparedWanted.rows
  rw [WeightedNearBankEnumeration.codes_length_eq_nearWords_card]
  exact (Finset.card_le_univ _).trans_eq (by simp [TritWord])

theorem grouped_end {base group groups N nb : ℕ} (hg : group<groups) :
    base+group*((N+1)*nb)+N*nb+nb≤base+groups*((N+1)*nb) := by
  have hh := Nat.mul_le_mul_right ((N+1)*nb) (Nat.succ_le_of_lt hg)
  nlinarith

/-- Builds every actual frontend guard, including its per-query near plan,
from the canonical source/wanted arrays and scalar arena capacities. -/
theorem ready {lim : Limits} {d : ℕ} (maps : Fin F→Weight m p) (τ cap : ℕ)
    (localQ : WeightedGlobalGoodOutputCatalog.Output m) (I : Input) (μ : ℕ→ℤ)
    (leftWeight rightWeight : ℕ→ℤ) (hF : 1<F) (hN : 0<N m r)
    (hw : (lim.space : ℤ)≤lim.word)
    (C : Capacity (lim := lim) (d := d) (r := r) maps τ cap I)
    (hcodes : Seg μ I.prefixFree ((bankCodes m r).map (fun c => (c : ℤ))))
    (hrecords : Seg μ (addr I.free I.capacity 19) (TernaryWantedBatchIndex.cells (entries (r := r) maps τ I)))
    (hleft : ∀i<I.nB, |leftWeight i|≤(I.weightCap : ℤ))
    (hright : ∀i<I.nC, |rightWeight i|≤(I.weightCap : ℤ)) :
    WeightedCountExecutionFactory.Ready (front (r := r) maps τ cap localQ I) lim d μ
      ((source (r := r) maps cap I false).values (WeightedBankCanonical.enumeration (N m r) (cut m r)).word leftWeight)
      ((source (r := r) maps cap I true).values (WeightedBankCanonical.enumeration (N m r) (cut m r)).word rightWeight) := by
  let n := N m r
  let A := valueCap (r := r) maps cap I
  let S := front (r := r) maps τ cap localQ I
  have hn : nb m r<2^(2*n) := bank_size hN
  have hnC : n≤I.capacity := by
    have := C.powers
    dsimp [n]
    omega
  have hcountC : S.count≤I.capacity := by
    have := C.records
    dsimp [S,front]
    omega
  have h54 : addr I.free I.capacity 54≤lim.space := (before (i := 54) (j := slots) (by decide) (by omega : 0≤I.capacity)).trans C.endSpace
  have hstageF : S.fbase+S.groups*((n+1)*nb m r)≤S.gbase := before (by decide) C.stages
  have hstageG : S.gbase+S.groups*((n+1)*nb m r)≤S.hbase := before (by decide) C.stages
  have hstageH : S.hbase+S.groups*((n+1)*nb m r)≤S.dst := before (by decide) C.stages
  have hDst : S.dst+S.count≤addr I.free I.capacity 54 := before (by decide) hcountC
  obtain ⟨wlookup,wN,wstride,wtail,wforward,wproduct,winverse⟩ :=
    WeightedGlobalFrontendResources.bank_controls n (nb m r) (F^r) S.count (3^n) A
  obtain ⟨_,_,_,_,_,_,_,wgroup,wcount⟩ :=
    WeightedGlobalFrontendResources.controls n (nb m r) (F^r) S.count (3^n) A
  have w := C.word
  refine {
    hw:=hw
    ha:=C.prefixBank
    hfs:=before (by decide) C.bankValues
    hgs:=before (by decide) C.bankValues
    hmeta:=before (by decide) C.metadata
    hpows:=before (by decide) C.powers
    hfg:=hstageF
    hgh:=hstageG
    hHdst:=hstageH
    hword:=(Int.ofNat_le.mpr wlookup).trans w
    hNword:=?_
    hgroupsWord:=?_
    hcodes:=WeightedBankCanonical.read_of_seg μ hcodes
    hsorted:=WeightedBankCanonical.sorted n (cut m r)
    hF:=fun g hg W => WeightedGlobalArenaSourceValues.bound maps cap I false leftWeight g W hleft
    hG:=fun g hg W => WeightedGlobalArenaSourceValues.bound maps cap I true rightWeight g W hright
    hforwardWord:=?_
    hproductWord:=(Int.ofNat_le.mpr wproduct).trans w
    hinverseWord:=?_
    hL:=le_rfl
    hn:=hn
    hrecords:=before (by decide) C.records
    hdst:=hDst
    hspace:=h54
    hreadGroup:=?_
    hreadQ:=?_
    hgroup:=?_
    hRank:=?_
    hcountWord:=?_
    hstrideWord:=(Int.ofNat_le.mpr wstride).trans w
    htailWord:=(Int.ofNat_le.mpr wtail).trans w
    hplan:=?_
    htime:=?_
    hd:=by
      have := C.depth
      dsimp [front,nearConfig,WeightedGlobalArenaFrontendResources.config]
      omega }
  · exact_mod_cast (Int.ofNat_le.mpr wN).trans w
  · exact_mod_cast (Int.ofNat_le.mpr wgroup).trans w
  · exact_mod_cast (Int.ofNat_le.mpr wforward).trans w
  · exact_mod_cast (Int.ofNat_le.mpr winverse).trans w
  · intro j hj
    exact (TernaryWantedBatchIndex.read_three _ hrecords hj).2.2
  · intro j hj
    have hh := (TernaryWantedBatchIndex.read_three _ hrecords hj).2.1
    rw [←WeightedGlobalArenaQueryModel.setup_address (τ := τ) (cap := cap) (localQ := localQ) hj] at hh
    exact hh
  · intro j hj
    exact WeightedGlobalArenaQueryModel.setup_group_lt hF hj
  · intro j hj
    change cacheCost ((setup (r := r) maps τ cap localQ I).front.Q j)=cacheCost ((setup (r := r) maps τ cap localQ I).front.Qstar)
    rw [WeightedGlobalDimensionBounds.cost_eq_counts,WeightedGlobalDimensionBounds.cost_eq_counts]
    rw [WeightedGlobalArenaQueryModel.setup_same_type hj 1,WeightedGlobalArenaQueryModel.setup_same_type hj 2]
  · exact_mod_cast (Int.ofNat_le.mpr wcount).trans w
  · intro j hj
    have hg := WeightedGlobalArenaQueryModel.setup_group_lt (maps := maps) (τ := τ) (cap := cap) (localQ := localQ) hF hj
    change S.group j<F^r at hg
    have hFend := (grouped_end (base := S.fbase) (N := n) (nb := nb m r) hg).trans hstageF
    have hGend := (grouped_end (base := S.gbase) (N := n) (nb := nb m r) hg).trans hstageG
    have hHend := (grouped_end (base := S.hbase) (N := n) (nb := nb m r) hg).trans hstageH
    have ha : alphaRank m=65171127002537177382*m := by
      unfold alphaRank fixedAlpha
      change 53453927891299403810*m+2*(5858599555618886786*m)=65171127002537177382*m
      ring
    have hs : 3413539902549447179746664*(r*alphaRank m)≤2*cut m r := by
      rw [ha]
      dsimp [cut,LightWeightedGlobalPrefixSetup.T]
      nlinarith
    have ht : cut m r≤3413539902549447179746664*n := by
      simpa [cut,n,N,LightWeightedGlobalPrefixSetup.N,fixedLength,Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using (LightWeightedGlobalPrefixSetup.dimensions m r).2.2
    have hDegree : r*alphaRank m≤2*n := by
      rw [ha]
      dsimp [n,N,LightWeightedGlobalPrefixSetup.N,fixedLength]
      nlinarith
    have hout : cut m r<cacheCost (S.Q j) := by
      change cut m r<cacheCost ((setup (r := r) maps τ cap localQ I).front.Q j)
      rw [WeightedGlobalDimensionBounds.cost_eq_counts,
        WeightedGlobalArenaQueryModel.setup_typed (maps := maps) (τ := τ) (cap := cap) (localQ := localQ) hj 1,
        WeightedGlobalArenaQueryModel.setup_typed (maps := maps) (τ := τ) (cap := cap) (localQ := localQ) hj 2]
      have hpos : 0<r*m := by
        dsimp [N,fixedLength] at hN
        nlinarith
      dsimp [cut,LightWeightedGlobalPrefixSetup.T,fixedPi]
      nlinarith
    have hH54 : S.hbase+S.group j*((n+1)*nb m r)+(n+1)*nb m r≤addr I.free I.capacity 54 := by
      simpa only [Nat.add_mul,Nat.one_mul,Nat.add_assoc] using
        (hHend.trans (before (i := 53) (j := 54) (by decide) (by omega : 0≤I.capacity)))
    have hp := WeightedGlobalArenaFrontendResources.plan (S.Q j) S.E
      ((source (r := r) maps cap I false).values S.E.word leftWeight (S.group j))
      ((source (r := r) maps cap I true).values S.E.word rightWeight (S.group j))
      (rows_le (S.Q j)) C.nearRows hnC C.powers C.nearMetadata C.division ht hDegree hDegree hs hs hn
      ((rows_le (S.Q j)).trans_lt (by exact (Nat.pow_lt_pow_left (by decide) (by omega) : 3^n<4^n) |>.trans_eq (four_pow n)))
      bank_pos (C.prefixBank.trans (before (by decide) (by omega : 0≤I.capacity)))
      (hFend.trans (before (by decide) (by omega : 0≤I.capacity)))
      (hGend.trans (before (by decide) (by omega : 0≤I.capacity)))
      hH54
      C.endSpace hw C.word
      (WeightedGlobalArenaSourceValues.homogeneous maps cap I false leftWeight (S.group j))
      (WeightedGlobalArenaSourceValues.homogeneous maps cap I true rightWeight (S.group j))
      (fun W => WeightedGlobalArenaSourceValues.bound maps cap I false leftWeight (S.group j) W hleft)
      (fun W => WeightedGlobalArenaSourceValues.bound maps cap I true rightWeight (S.group j) W hright)
      hout (WeightedBankCanonical.sorted n (cut m r))
    exact hp
  · intro j hj
    rw [WeightedGlobalCountFrontendBudget.prepared_time_sourceConfig]
    apply le_trans _ C.time
    exact Finset.le_sup (f := fun Q => LightWeightedPreparedWanted.time
      (nearConfig (m := m) (r := r) I false A) (nearConfig (m := m) (r := r) I true A) Q)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _,WeightedGlobalArenaQueryModel.setup_typed hj⟩)

end ThreeSum.WeightedGlobalArenaCountReady
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/


