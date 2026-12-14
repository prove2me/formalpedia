-- Prove2me | Definitions.hex_dd.hex_cc.Def_WSubmissionWeightedGlobalLightTernaryPrefixLoop
-- name    : WSubmissionWeightedGlobalLightTernaryPrefixLoop
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-14T15:31:23.312643+00:00
-- url     : https://prove2.me/theorems/ddccd73e-6687-52f0-a765-f058d41309c0
-- title:
--   W module Submission.Weighted.Global.LightTernaryPrefixLoop
-- statement:
--   Deterministic integer 3SUM in O(n^1.9202794081847461) word-RAM time: a single word-RAM program decides 3SUM on every instance, and for every kappa its running time is O(n^r) with r = 19202794081847461/10^16 on inputs of polynomial magnitude, for all sufficiently large word sizes. The internal threshold is 1920279408184742288378697551909589122/10^36, strictly below the stated rational. mvp593/math 3sum.
-- source:
--   mvp593/math 3sum/publish (Apache-2.0; Wang Jiong-han weighted cache, c0ldzy17/floration ternary construction, Wharton/Bojnal; benchmark Alman-Vassilevska Williams via Anthropic). Lean v4.33.1 native. Internal exponent 1920279408184742288378697551909589122/10^36; mission specialization at 19202794081847461/10^16 by norm_num.

import Definitions.hex_1e.hex_ae.Def_WSubmissionWeightedGlobalBank
import Definitions.hex_31.hex_95.Def_WSubmissionWeightedGlobalLightTernarySeedController
import Definitions.hex_13.hex_6b.Def_WSubmissionWeightedGlobalLightTernaryPrefixSetup
import Definitions.hex_16.hex_ad.Def_WSubmissionThreeSumLightTernaryInitialKeys
import Definitions.hex_24.hex_72.Def_WSubmissionThreeSumLightTernaryCommitKeys
import Definitions.hex_24.hex_53.Def_WSubmissionThreeSumLightTernaryCommitSpan
import Definitions.hex_74.hex_76.Def_WSubmissionThreeSumLightTernaryRepeatWord
import Definitions.hex_5a.hex_42.Def_WSubmissionThreeSumLightTernaryBudgetStep
import Definitions.hex_e5.hex_c1.Def_WSubmissionThreeSumApspLangLibCopy
import Definitions.hex_8d.hex_b2.Def_WSubmissionThreeSumApspLangLibSeg
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
/-
Adapted from proof-factory/3sum-bound, commit
8af82141280754b0c46d3dacb926426265da6f99. Apache-2.0.
Global caller migration for weighted caches and the new rational type.
This source is a proof obligation until it has passed Lean checking.
-/

/-! Concrete outer prefix program. The 106-word and 48-word templates are
constructed by the arena initializer. This module updates every
prefix-dependent scalar by executing arithmetic and verified kernels. -/
noncomputable section
namespace ThreeSum.LightWeightedGlobalPrefixLoop
open Light
set_option maxHeartbeats 7000000
set_option maxRecDepth 24000

def headerWrites : List (ℕ×ℕ) := [
  (6,3),(12,19),(14,17),(15,16),(16,18),(17,14),(21,21),(22,15),
  (29,3),(35,19),(37,17),(38,16),(39,18),(40,14),(44,21),(45,15),
  (46,12),(47,17),(48,16),(50,14),(52,15),
  (58,12),(62,17),(63,16),(64,28),(65,14),(66,13),(71,22),(72,14),
  (75,12),(79,17),(80,16),(81,29),(82,14),(83,13),(88,22),(89,14),
  (93,27),(95,26),(102,23),(103,24)]

def stores : List (ℕ×ℕ)→ Stmt
  | []=>.skip
  | (field,reg)::xs=>.store (v 1 +' k field) (v reg) ;; stores xs

/-- [template106,live106,prefixHeader8,s,m,p,powerOld,alpha2,alphaRank,
localQcode,wordRadix,J]. All pointer fields are from the actual arena. -/
def headerBody : Stmt :=
  .call 189 [v 0,v 1,k 106] 30 ;;
  .set 12 (M (v 2)) ;;
  .set 13 (M (v 2 +' k 1)) ;;
  .set 14 (M (v 2 +' k 2)) ;;
  .set 15 (M (v 2 +' k 3)) ;;
  .set 16 (M (v 2 +' k 4)) ;;
  .set 17 (M (v 2 +' k 5)) ;;
  .set 18 (M (v 2 +' k 6)) ;;
  .set 19 (v 6 *' v 5) ;;
  .set 20 (v 7 *' v 3) ;;
  .call 180 [k 2,v 20] 21 ;;
  .set 22 (v 8 *' v 3) ;;
  .set 23 ((v 12 +' k 1) *' v 16) ;;
  .set 24 (v 12 *' v 16) ;;
  .set 25 (k 3411048638174217874777508 *' v 22 +' k 7473793125687914907468 *' v 20) ;;
  .set 26 (v 25 -' v 13 -' k 1) ;;
  .call 190 [v 9,v 10,v 3] 27 ;;
  .set 28 (M (v 0 +' k 99) +' v 24) ;;
  .set 29 (M (v 0 +' k 100) +' v 24) ;;
  stores headerWrites ;;
  .store (v 1 +' k 104) (k 0) ;;
  .set 0 (v 19)

def seedArgs : List Expr := (List.range 48).map (fun i=>M (v 3 +' k i))

/-- [m,F,p,liveSeed48,template106,live106,prefixFree,alpha2,alphaRank,
localQcode,wordRadix,J,a,b,scaleBase,j,powerOld]. The bank is built for s=j+1. -/
def prepareBody : Stmt :=
  .set 17 (v 15 +' k 1) ;;
  .call 184 [v 17,v 0,v 1,v 6] 18 ;;
  .call 191 [v 4,v 5,v 18,v 17,v 0,v 2,v 16,v 7,v 8,v 9,v 10,v 11] 19 ;;
  .store (v 3 +' k 4) (v 16) ;;
  .store (v 3 +' k 6) (v 16) ;;
  .store (v 3 +' k 24) (v 5) ;;
  .store (v 3 +' k 39) (v 17) ;;
  .call 195 [v 3 +' k 41,v 2,v 12,v 13,v 14] 26 ;;
  .set 0 (v 19)

def stepBody : Stmt :=
  .call 196 [v 0,v 1,v 2,v 3,v 4,v 5,v 6,v 7,v 8,v 9,v 10,v 11,v 12,v 13,v 14,v 15,v 16] 19 ;;
  .call 178 seedArgs 26 ;;
  .call 188 [M (v 3 +' k 9),M (v 3 +' k 8),M (v 3 +' k 10),
    M (v 3 +' k 13),M (v 3 +' k 12),M (v 3 +' k 14),
    M (v 3 +' k 17),M (v 3 +' k 16),M (v 3 +' k 18)] 26 ;;
  .call 189 [M (v 3 +' k 47),M (v 3 +' k 3),v 19 *' v 11] 26 ;;
  .set 0 (v 19)

/-- [rounds,m,F,p,liveSeed48,template106,live106,prefixFree,alpha2,
alphaRank,localQcode,wordRadix,J,a,b,scaleBase]. -/
def roundArgs : List Expr :=
  [v 1,v 2,v 3,v 4,v 5,v 6,v 7,v 8,v 9,v 10,v 11,v 12,v 13,v 14,v 15,v 17,v 16]
def loopBody : Stmt :=
  .set 16 (k 1) ;;
  .for 17 (v 0) (.call 192 roundArgs 18 ;; .set 16 (v 18)) ;;
  .set 0 (v 16)

/-- The same sixteen loop arguments followed by the actual seed template pointer.
The old keys and empty digit span are initialized by real zero fills. -/
def initBody : Stmt :=
  .call 189 [v 16,v 4,k 48] 17 ;;
  .call 186 [M (v 4 +' k 8),M (v 4 +' k 10),M (v 4 +' k 12),
    M (v 4 +' k 14),M (v 4 +' k 16),M (v 4 +' k 18)] 17 ;;
  .call 0 [M (v 4 +' k 3),v 12,k 0] 17 ;;
  .call 193 [v 0,v 1,v 2,v 3,v 4,v 5,v 6,v 7,v 8,v 9,v 10,v 11,v 12,v 13,v 14,v 15] 0

def priorProcs (p R S K : ℕ) (raws : List ℤ) (words maps : List ℕ)
    (xl yl zl xr yr zr : List ℤ) : Program :=
  LightWeightedGlobalSeedController.program p R S K raws words maps xl yl zl xr yr zr++
    LightWeightedGlobalPrefixSetup.allocatedProgram.map (ReportingHostRelocation.relocate 179)++
    LightTernaryInitialKeys.program.map (ReportingHostRelocation.relocate 185)++
    LightTernaryCommitKeys.program.map (ReportingHostRelocation.relocate 187)++
    LightTernaryCommitSpan.program.map (ReportingHostRelocation.relocate 189)

def program (p R S K : ℕ) (raws : List ℤ) (words maps : List ℕ)
    (xl yl zl xr yr zr : List ℤ) : Program :=
  priorProcs p R S K raws words maps xl yl zl xr yr zr++
    [LightTernaryRepeatWord.body,headerBody,stepBody,loopBody,initBody,LightTernaryBudgetStep.body,prepareBody]

@[simp] theorem prefix_length (p R S K : ℕ) (raws : List ℤ) (words maps : List ℕ)
    (xl yl zl xr yr zr : List ℤ) :
    (priorProcs p R S K raws words maps xl yl zl xr yr zr).length=190 := by
  simp [priorProcs,LightWeightedGlobalPrefixSetup.allocatedProgram,LightWeightedGlobalPrefixSetup.program,
    LightTernaryInitialKeys.program,LightTernaryCommitKeys.program,LightTernaryCommitSpan.program]

@[simp] theorem program_length (p R S K : ℕ) (raws : List ℤ) (words maps : List ℕ)
    (xl yl zl xr yr zr : List ℤ) :
    (program p R S K raws words maps xl yl zl xr yr zr).length=197 := by simp [program]

def args (rounds m F p liveSeed template liveHeader prefixFree alpha2 alphaRank localQ radix J a b scaleBase : ℕ) : List ℤ :=
  [rounds,m,F,p,liveSeed,template,liveHeader,prefixFree,alpha2,alphaRank,localQ,radix,J,a,b,scaleBase]

def stepArgs (m F p liveSeed template liveHeader prefixFree alpha2 alphaRank localQ radix J a b scaleBase j power : ℕ) : List ℤ :=
  [m,F,p,liveSeed,template,liveHeader,prefixFree,alpha2,alphaRank,localQ,radix,J,a,b,scaleBase,j,power]

def time (r stepTime : ℕ) : ℕ := r*(stepTime+200)+100

def Inv (argv : List ℤ) (p : ℕ) (I : ℕ→ (ℕ→ ℤ)→ Prop) (j : ℕ) (σ : State) : Prop :=
  ∃ ret ν, σ=⟨frame (argv++[((p^j:ℕ):ℤ),(j:ℤ),ret]),ν⟩ ∧ I j ν

/-- Phase interface for the actual fixed outer loop. The concrete step is
entry180 above, not an externally supplied procedure. Its execution receipt
is discharged by the source/score/span factories in the whole controller. -/
theorem loop_meets {lim : Limits} {P : Program}
    {pMain rounds m F p liveSeed template liveHeader prefixFree alpha2 alphaRank localQ radix J a b scaleBase d T : ℕ}
    (hmain : P[pMain]?=some loopBody) (μ : ℕ→ ℤ) (I : ℕ→ (ℕ→ ℤ)→ Prop)
    (hstart : I 0 μ) (hr : (rounds:ℤ)≤ lim.word) (hd : d<lim.depth)
    (hpower : ∀ j≤ rounds, ((p^j:ℕ):ℤ)≤ lim.word)
    (hstep : ∀ j<rounds, ∀ ν, I j ν→
      Meets lim P 192 (d+1)
        (stepArgs m F p liveSeed template liveHeader prefixFree alpha2 alphaRank localQ radix J a b scaleBase j (p^j))
        ν T (fun z ξ=>z=((p^(j+1):ℕ):ℤ) ∧ I (j+1) ξ)) :
    Meets lim P pMain d
      (args rounds m F p liveSeed template liveHeader prefixFree alpha2 alphaRank localQ radix J a b scaleBase)
      μ (time rounds T) (fun z ν=>z=((p^rounds:ℕ):ℤ) ∧ I rounds ν) := by
  let argv:= args rounds m F p liveSeed template liveHeader prefixFree alpha2 alphaRank localQ radix J a b scaleBase
  have h1 : (1:ℤ)≤ lim.word := by simpa using hpower 0 (Nat.zero_le _)
  apply Meets.of_body hmain
  change Ends _ _ _ _ ⟨frame argv,μ⟩ _ _
  unfold loopBody time
  (focus
    (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
    refine Ends.setToThen (1:ℕ) ?_ ?_ ?_
    on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] <;> first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega)))
    on_goal -1 => (focus
                    try have := Std.space_le (by assumption)
                    try have := Std.const_le (by assumption)
                    simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
    try with_unfolding_none refine Ends.skip ?_)
  refine Ends.pieceThen (Ends.for (T:= rounds*(T+150)+30)
    (Q:= Inv argv p I rounds) (Inv argv p I) rounds (T+100)
    ?start ?round ?done ?bound) ?after (hT:= by (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] <;> first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega))))
  case start =>
    refine ⟨0,μ,?_,hstart⟩
    simp only [Inv,argv,args,pow_zero,update_frame_setLocal,setLocal]
    congr 1
    exact (frame_append_zeros _ 1).symm
  case round =>
    rintro j σ hj hc ⟨ret,ν,rfl,hI⟩
    have hh:= hstep j hj ν hI
    have hcost : (roundArgs.map Expr.cost).sum=17 := by decide
    (focus
      (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
      first | refine Ends.callToThen (hh _ (by omega)) ?_ ?_ ?_ ?_ | refine Ends.callToThen (hh) ?_ ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, argv,args,stepArgs,roundArgs] <;> first | omega | (ring_nf; omega)) | omega | (simp [argv,args,stepArgs,roundArgs] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => omega
      on_goal -1 => (focus
                      try have := Std.space_le (by assumption)
                      try have := Std.const_le (by assumption)
                      simp [Limits.Addr, abs_le, -abs_mul, argv,args,stepArgs,roundArgs] <;> omega)
      on_goal -1 => (rintro z ξ ⟨hz,hnext⟩ <;> try with_unfolding_none refine Ends.skip ?_))
    have hfit:= hpower (j+1) (by omega)
    (focus
      (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
      refine Ends.setToThen (p^(j+1):ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, argv,args,hz] <;> first | omega | (ring_nf; omega)) | omega | (simp [argv,args,hz] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => (focus
                      try have := Std.space_le (by assumption)
                      try have := Std.const_le (by assumption)
                      simp [Limits.Addr, abs_le, -abs_mul, argv,args,hz] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
    refine ⟨by simp [argv,args],z,ξ,?_,hnext⟩
    simp [argv,args,update_frame_setLocal]
  case done =>intro σ _ hI; exact hI
  case bound =>rintro j σ hj hc ⟨ret,ν,rfl,hI⟩; (focus
                                                  try have := Std.space_le (by assumption)
                                                  try have := Std.const_le (by assumption)
                                                  simp [Limits.Addr, abs_le, -abs_mul, argv,args] <;> omega)
  case after =>
    rintro σ ⟨ret,ν,rfl,hI⟩
    have hf:= hpower rounds le_rfl
    (focus
      (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
      refine Ends.setToThen (p^rounds:ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, argv,args] <;> first | omega | (ring_nf; omega)) | omega | (simp [argv,args] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => (focus
                      try have := Std.space_le (by assumption)
                      try have := Std.const_le (by assumption)
                      simp [Limits.Addr, abs_le, -abs_mul, argv,args] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
    exact ⟨rfl,hI⟩

end ThreeSum.LightWeightedGlobalPrefixLoop
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/


