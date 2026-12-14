-- Prove2me | Definitions.hex_52.hex_8d.Def_WSubmissionWeightedGlobalLightTernaryPrefixInit
-- name    : WSubmissionWeightedGlobalLightTernaryPrefixInit
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-14T20:04:06.870142+00:00
-- url     : https://prove2.me/theorems/528db351-cd6d-5044-ae62-4554450a7452
-- title:
--   W module Submission.Weighted.Global.LightTernaryPrefixInit
-- statement:
--   Deterministic integer 3SUM in O(n^1.9202794081847461) word-RAM time: a single word-RAM program decides 3SUM on every instance, and for every kappa its running time is O(n^r) with r = 19202794081847461/10^16 on inputs of polynomial magnitude, for all sufficiently large word sizes. The internal threshold is 1920279408184742288378697551909589122/10^36, strictly below the stated rational. mvp593/math 3sum.
-- source:
--   mvp593/math 3sum/publish (Apache-2.0; Wang Jiong-han weighted cache, c0ldzy17/floration ternary construction, Wharton/Bojnal; benchmark Alman-Vassilevska Williams via Anthropic). Lean v4.33.1 native. Internal exponent 1920279408184742288378697551909589122/10^36; mission specialization at 19202794081847461/10^16 by norm_num.

import Definitions.hex_1e.hex_ae.Def_WSubmissionWeightedGlobalBank
import Definitions.hex_cb.hex_76.Def_WSubmissionWeightedGlobalLightTernaryPrefixPhases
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
namespace ThreeSum.LightWeightedGlobalPrefixInit
open Light LightWeightedGlobalSeedScoreFactory LightWeightedGlobalControllerFactory LightWeightedGlobalPrefixLoop
open LightWeightedGlobalPrefixPhases
set_option maxHeartbeats 8000000
set_option maxRecDepth 24000

theorem initial_keys {lim : Limits} {P : Program} {d : ℕ}
    (hfill : P[185]?=some fillBody)
    (hmain : P[186]?=some (ReportingHostRelocation.relocate 185 LightTernaryInitialKeys.body))
    (C : Config) (μ : ℕ→ℤ) (hw : (lim.space:ℤ)≤lim.word)
    (hBC : C.Bold+C.nB≤C.Cold) (hCO : C.Cold+C.nC≤C.Oold)
    (hO : C.Oold+C.nO≤lim.space) (hd : d<lim.depth) :
    Meets lim P 186 d [C.Bold,C.nB,C.Cold,C.nC,C.Oold,C.nO] μ
      (LightTernaryInitialKeys.time C.nB C.nC C.nO)
      (fun r ν=>r=0 ∧ (∀i<C.nB,ν (C.Bold+i)=0) ∧ (∀i<C.nC,ν (C.Cold+i)=0) ∧
        (∀i<C.nO,ν (C.Oold+i)=0) ∧ (∀x,x<C.Bold ∨ C.Oold+C.nO≤x→ν x=μ x)) :=by
  have hBspace : C.Bold+C.nB≤lim.space:=by omega
  have hCspace : C.Cold+C.nC≤lim.space:=by omega
  apply Meets.of_body hmain
  simp only [LightTernaryInitialKeys.body,ReportingHostRelocation.relocate]
  unfold LightTernaryInitialKeys.time
  (focus
    (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
    first | refine Ends.callToThen (fill_meets (μ:=μ) (d:=d+1) (x:=(0:ℤ)) hfill hw hBspace _ (by omega)) ?_ ?_ ?_ ?_ | refine Ends.callToThen (fill_meets (μ:=μ) (d:=d+1) (x:=(0:ℤ)) hfill hw hBspace) ?_ ?_ ?_ ?_
    on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] <;> first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega)))
    on_goal -1 => omega
    on_goal -1 => (focus
                    try have := Std.space_le (by assumption)
                    try have := Std.const_le (by assumption)
                    simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
    on_goal -1 => (rintro rb μb ⟨hb,kb⟩ <;> try with_unfolding_none refine Ends.skip ?_))
  (focus
    (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
    first | refine Ends.callToThen (fill_meets (μ:=μb) (d:=d+1) (x:=(0:ℤ)) hfill hw hCspace _ (by omega)) ?_ ?_ ?_ ?_ | refine Ends.callToThen (fill_meets (μ:=μb) (d:=d+1) (x:=(0:ℤ)) hfill hw hCspace) ?_ ?_ ?_ ?_
    on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] <;> first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega)))
    on_goal -1 => omega
    on_goal -1 => (focus
                    try have := Std.space_le (by assumption)
                    try have := Std.const_le (by assumption)
                    simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
    on_goal -1 => (rintro rc μc ⟨hc,kc⟩ <;> try with_unfolding_none refine Ends.skip ?_))
  (focus
    (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
    first | refine Ends.callToThen (fill_meets (μ:=μc) (d:=d+1) (x:=(0:ℤ)) hfill hw hO _ (by omega)) ?_ ?_ ?_ ?_ | refine Ends.callToThen (fill_meets (μ:=μc) (d:=d+1) (x:=(0:ℤ)) hfill hw hO) ?_ ?_ ?_ ?_
    on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] <;> first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega)))
    on_goal -1 => omega
    on_goal -1 => (focus
                    try have := Std.space_le (by assumption)
                    try have := Std.const_le (by assumption)
                    simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
    on_goal -1 => (rintro ro ν ⟨ho,ko⟩ <;> try with_unfolding_none refine Ends.skip ?_))
  (focus
    (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
    refine Ends.setToThen (0:ℕ) ?_ ?_ ?_
    on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] <;> first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega)))
    on_goal -1 => (focus
                    try have := Std.space_le (by assumption)
                    try have := Std.const_le (by assumption)
                    simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
    try with_unfolding_none refine Ends.skip ?_)
  dsimp only
  refine ⟨by simp,?_,?_,?_,?_⟩
  · intro i hi
    rw [ko _ (by omega),kc _ (by omega)]
    exact (hb i (by simpa using hi)).trans (List.getElem_replicate _)
  · intro i hi
    rw [ko _ (by omega)]
    exact (hc i (by simpa using hi)).trans (List.getElem_replicate _)
  · intro i hi
    exact (ho i (by simpa using hi)).trans (List.getElem_replicate _)
  · intro x hx
    rw [ko x (by omega),kc x (by omega),kb x (by omega)]

def Initialized (C : Config) (seed : ℕ) (values : List ℤ) (μ ν : ℕ→ℤ) : Prop :=
  Seg ν seed values ∧ (∀i<C.nB,ν (C.Bold+i)=0) ∧ (∀i<C.nC,ν (C.Cold+i)=0) ∧
    (∀i<C.nO,ν (C.Oold+i)=0) ∧ (∀i<C.J,ν (C.catalog+i)=0) ∧
    (∀x,(x<seed ∨ seed+48≤x)→(x<C.Bold ∨ C.Oold+C.nO≤x)→
      (x<C.catalog ∨ C.catalog+C.J≤x)→ν x=μ x)

def time (C : Config) (rounds T : ℕ) : ℕ :=
  copyTime 48+LightTernaryInitialKeys.time C.nB C.nC C.nO+fillTime C.J+LightWeightedGlobalPrefixLoop.time rounds T+1000

/-- Entry182 constructs the live header, zero old keys and the actual empty
catalog, then executes the actual loop supplied by its pure phase plan. -/
theorem meets {lim : Limits} {C : Config}
    {rounds m F p seed template host prefixFree alpha2 alphaRank localQ radix J a b scale seedTemplate
      depth K R S T n dB dC dP tB tC tP newSpan : ℕ}
    {raws : List ℤ} {words maps : List ℕ} {xl yl zl xr yr zr : List ℤ}
    (μ : ℕ→ℤ) (hw : (lim.space:ℤ)≤lim.word)
    (htemplate : seedTemplate+48≤seed) (hseed : seed+48≤C.Bold)
    (hBC : C.Bold+C.nB≤C.Cold) (hCO : C.Cold+C.nC≤C.Oold)
    (hCatalog : C.Oold+C.nO≤C.catalog) (hSpace : C.catalog+C.J≤lim.space)
    (hJ : J=C.J) (hd : depth+1<lim.depth)
    (hvalues : Seg μ seedTemplate (LightWeightedGlobalPrefixFinish.header C n dB dC dP tB tC tP newSpan))
    (loops : ∀ν, Initialized C seed (LightWeightedGlobalPrefixFinish.header C n dB dC dP tB tC tP newSpan) μ ν→
      LoopPlan lim rounds m F p seed template host prefixFree alpha2 alphaRank localQ radix J a b scale
        (depth+1) K R S T raws words maps xl yl zl xr yr zr ν) :
    Meets lim (program p R S K raws words maps xl yl zl xr yr zr) 194 depth
      (args rounds m F p seed template host prefixFree alpha2 alphaRank localQ radix J a b scale++[(seedTemplate:ℤ)])
      μ (time C rounds T)
      (fun z ω=>z=((p^rounds:ℕ):ℤ) ∧ ∃ν,∃h:Initialized C seed
        (LightWeightedGlobalPrefixFinish.header C n dB dC dP tB tC tP newSpan) μ ν,(loops ν h).invariant rounds ω) :=by
  let values:=LightWeightedGlobalPrefixFinish.header C n dB dC dP tB tC tP newSpan
  have hlen : values.length=48:=LightWeightedGlobalPrefixFinish.header_length _ _ _ _ _ _ _ _ _
  let P:=program p R S K raws words maps xl yl zl xr yr zr
  have L:=program_library p R S K raws words maps xl yl zl xr yr zr
  have hfill : P[0]?=some fillBody:=by rfl
  have hseedSpace : seed+48≤lim.space:=by omega
  have hc:=copy_meets (P:=P) (d:=depth+1) (μ:=μ) L.spanCopy hw
    (show seedTemplate+48≤lim.space by omega) hseedSpace (Or.inl htemplate)
  apply Meets.of_body L.initial
  unfold initBody time
  (focus
    (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
    first | refine Ends.callToThen (hc _ (by omega)) ?_ ?_ ?_ ?_ | refine Ends.callToThen (hc) ?_ ?_ ?_ ?_
    on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, args] <;> first | omega | (ring_nf; omega)) | omega | (simp [args] <;> first | omega | (ring_nf; omega)))
    on_goal -1 => omega
    on_goal -1 => (focus
                    try have := Std.space_le (by assumption)
                    try have := Std.const_le (by assumption)
                    simp [Limits.Addr, abs_le, -abs_mul, args] <;> omega)
    on_goal -1 => (rintro copied ξ ⟨hcopied,hcopy⟩ <;> try with_unfolding_none refine Ends.skip ?_))
  have hξseg : Seg ξ seed values:=by
    intro i hi
    exact (hcopied i (by omega)).trans (hvalues i hi)
  have hξread (i : ℕ) (hi : i<48) :=hξseg.getD (by simpa only [hlen] using hi) 0
  have hξ3 : ξ ((seed:ℤ)+3).toNat=(C.catalog:ℤ) :=by
    rw [show ((seed:ℤ)+3).toNat=seed+3 by omega]
    simpa [values,LightWeightedGlobalPrefixFinish.header,LightWeightedGlobalSeedController.args,Config.argv,withSeed,LightWeightedGlobalSeedScore.args] using hξseg.getD (i:=3) (by simp [values]) 0
  have hξ8 : ξ ((seed:ℤ)+8).toNat=(C.Bold:ℤ) :=by
    rw [show ((seed:ℤ)+8).toNat=seed+8 by omega]
    simpa [values,LightWeightedGlobalPrefixFinish.header,LightWeightedGlobalSeedController.args,Config.argv,withSeed,LightWeightedGlobalSeedScore.args] using hξseg.getD (i:=8) (by simp [values]) 0
  have hξ10 : ξ ((seed:ℤ)+10).toNat=(C.nB:ℤ) :=by
    rw [show ((seed:ℤ)+10).toNat=seed+10 by omega]
    simpa [values,LightWeightedGlobalPrefixFinish.header,LightWeightedGlobalSeedController.args,Config.argv,withSeed,LightWeightedGlobalSeedScore.args] using hξseg.getD (i:=10) (by simp [values]) 0
  have hξ12 : ξ ((seed:ℤ)+12).toNat=(C.Cold:ℤ) :=by
    rw [show ((seed:ℤ)+12).toNat=seed+12 by omega]
    simpa [values,LightWeightedGlobalPrefixFinish.header,LightWeightedGlobalSeedController.args,Config.argv,withSeed,LightWeightedGlobalSeedScore.args] using hξseg.getD (i:=12) (by simp [values]) 0
  have hξ14 : ξ ((seed:ℤ)+14).toNat=(C.nC:ℤ) :=by
    rw [show ((seed:ℤ)+14).toNat=seed+14 by omega]
    simpa [values,LightWeightedGlobalPrefixFinish.header,LightWeightedGlobalSeedController.args,Config.argv,withSeed,LightWeightedGlobalSeedScore.args] using hξseg.getD (i:=14) (by simp [values]) 0
  have hξ16 : ξ ((seed:ℤ)+16).toNat=(C.Oold:ℤ) :=by
    rw [show ((seed:ℤ)+16).toNat=seed+16 by omega]
    simpa [values,LightWeightedGlobalPrefixFinish.header,LightWeightedGlobalSeedController.args,Config.argv,withSeed,LightWeightedGlobalSeedScore.args] using hξseg.getD (i:=16) (by simp [values]) 0
  have hξ18 : ξ ((seed:ℤ)+18).toNat=(C.nO:ℤ) :=by
    rw [show ((seed:ℤ)+18).toNat=seed+18 by omega]
    simpa [values,LightWeightedGlobalPrefixFinish.header,LightWeightedGlobalSeedController.args,Config.argv,withSeed,LightWeightedGlobalSeedScore.args] using hξseg.getD (i:=18) (by simp [values]) 0
  have hk:=initial_keys L.initialFill L.initialMain C ξ hw hBC hCO (by omega) hd
  (focus
    (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
    first | refine Ends.callToThen (hk _ (by omega)) ?_ ?_ ?_ ?_ | refine Ends.callToThen (hk) ?_ ?_ ?_ ?_
    on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, args,hξ8,hξ10,hξ12,hξ14,hξ16,hξ18,LightTernaryInitialKeys.time,copyTime] <;> first | omega | (ring_nf; omega)) | omega | (simp [args,hξ8,hξ10,hξ12,hξ14,hξ16,hξ18,LightTernaryInitialKeys.time,copyTime] <;> first | omega | (ring_nf; omega)))
    on_goal -1 => omega
    on_goal -1 => (focus
                    try have := Std.space_le (by assumption)
                    try have := Std.const_le (by assumption)
                    simp [Limits.Addr, abs_le, -abs_mul, args,hξ8,hξ10,hξ12,hξ14,hξ16,hξ18,LightTernaryInitialKeys.time,copyTime] <;> omega)
    on_goal -1 => (rintro keyRet η ⟨hkeyRet,hB,hC,hO,hkeyKeep⟩ <;> try with_unfolding_none refine Ends.skip ?_))
  have hηseg : Seg η seed values:=by
    intro i hi
    rw [hkeyKeep _ (Or.inl (by omega))]
    exact hξseg i hi
  have hη3 : η ((seed:ℤ)+3).toNat=(C.catalog:ℤ) :=by
    rw [hkeyKeep _ (Or.inl (by omega))]
    exact hξ3
  have hzero:=fill_meets (P:=P) (d:=depth+1) (μ:=η) (dst:=C.catalog) (n:=C.J) (x:=(0:ℤ)) hfill hw hSpace
  (focus
    (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
    first | refine Ends.callToThen (hzero _ (by omega)) ?_ ?_ ?_ ?_ | refine Ends.callToThen (hzero) ?_ ?_ ?_ ?_
    on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, args,hη3,hJ,LightTernaryInitialKeys.time,copyTime] <;> first | omega | (ring_nf; omega)) | omega | (simp [args,hη3,hJ,LightTernaryInitialKeys.time,copyTime] <;> first | omega | (ring_nf; omega)))
    on_goal -1 => omega
    on_goal -1 => (focus
                    try have := Std.space_le (by assumption)
                    try have := Std.const_le (by assumption)
                    simp [Limits.Addr, abs_le, -abs_mul, args,hη3,hJ,LightTernaryInitialKeys.time,copyTime] <;> omega)
    on_goal -1 => (rintro spanRet ν ⟨hspan,hspanKeep⟩ <;> try with_unfolding_none refine Ends.skip ?_))
  have hinitial : Initialized C seed values μ ν:=by
    refine ⟨?_,?_,?_,?_,?_,?_⟩
    · exact hηseg.of_sameOutside hspanKeep (Or.inl (by omega))
    · intro i hi
      rw [hspanKeep _ (Or.inl (by omega))]
      exact hB i hi
    · intro i hi
      rw [hspanKeep _ (Or.inl (by omega))]
      exact hC i hi
    · intro i hi
      rw [hspanKeep _ (Or.inl (by omega))]
      exact hO i hi
    · intro i hi
      exact (hspan i (by simpa using hi)).trans (List.getElem_replicate _)
    · intro x hc hk hs
      rw [hspanKeep x hs,hkeyKeep x hk,hcopy x hc]
  have hloop:=(loops ν hinitial).run
  (focus
    (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
    first | refine Ends.callToThen (hloop _ (by omega)) ?_ ?_ ?_ ?_ | refine Ends.callToThen (hloop) ?_ ?_ ?_ ?_
    on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, args,LightTernaryInitialKeys.time,copyTime] <;> first | omega | (ring_nf; omega)) | omega | (simp [args,LightTernaryInitialKeys.time,copyTime] <;> first | omega | (ring_nf; omega)))
    on_goal -1 => omega
    on_goal -1 => (focus
                    try have := Std.space_le (by assumption)
                    try have := Std.const_le (by assumption)
                    simp [Limits.Addr, abs_le, -abs_mul, args,LightTernaryInitialKeys.time,copyTime] <;> omega)
    on_goal -1 => (rintro z ω ⟨hz,hω⟩ <;> try with_unfolding_none refine Ends.skip ?_))
  exact ⟨hz,ν,hinitial,hω⟩

end ThreeSum.LightWeightedGlobalPrefixInit
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/


