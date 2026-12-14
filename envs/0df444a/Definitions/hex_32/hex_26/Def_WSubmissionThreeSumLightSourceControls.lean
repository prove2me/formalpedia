-- Prove2me | Definitions.hex_32.hex_26.Def_WSubmissionThreeSumLightSourceControls
-- name    : WSubmissionThreeSumLightSourceControls
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-14T17:44:22.539368+00:00
-- url     : https://prove2.me/theorems/3226700c-4f41-5e68-9f91-4a89764c7b2a
-- title:
--   W module Submission.ThreeSum.LightSourceControls
-- statement:
--   Deterministic integer 3SUM in O(n^1.9202794081847461) word-RAM time: a single word-RAM program decides 3SUM on every instance, and for every kappa its running time is O(n^r) with r = 19202794081847461/10^16 on inputs of polynomial magnitude, for all sufficiently large word sizes. The internal threshold is 1920279408184742288378697551909589122/10^36, strictly below the stated rational. mvp593/math 3sum.
-- source:
--   mvp593/math 3sum/publish (Apache-2.0; Wang Jiong-han weighted cache, c0ldzy17/floration ternary construction, Wharton/Bojnal; benchmark Alman-Vassilevska Williams via Anthropic). Lean v4.33.1 native. Internal exponent 1920279408184742288378697551909589122/10^36; mission specialization at 19202794081847461/10^16 by norm_num.

import Definitions.hex_33.hex_5f.Def_WSubmissionThreeSumLightSourceControlsSpan
import Definitions.hex_01.hex_f3.Def_WSubmissionThreeSumLightDownsetSize
import Definitions.hex_6a.hex_7b.Def_WSubmissionThreeSumApspLangRegions
import Definitions.hex_ba.hex_ac.Def_WSubmissionThreeSumApspLangTactics
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

/-!
# Actual occurrence count, compact capacity, and exact bank stride

Only the block dimensions and previously constructed local schedule controls
are supplied. Scalar powering, the compact downset-size program, two actual
logarithms, and exact span arithmetic construct all three source controls.
-/

namespace ThreeSum.LightSourceControls

open Light GlobalEncoding LocalCoverBounds BlockSourceEncoding SubsetAddress

set_option maxHeartbeats 3500000
set_option maxRecDepth 16000

def spanWord (h J cut : ℕ) : ℕ :=
  SourceControlLayout.word J (J*(512*h)) (downsetCap (J*(512*h)) cut)
    (LightBlockSourceCatalog.count h J) (Nat.log 2 ((512*h)*localPrime h+1))
    (Nat.log 2 (LightBlockSourceBuild.endpointBound h J+1))

def word (h J cut : ℕ) : ℕ :=
  spanWord h J cut+(J*(512*h)+1)*2^(J*(512*h)+1)+(scheduleSize h+1)^(J+1)+
    2*((512*h)*localPrime h+1)+2*(LightBlockSourceBuild.endpointBound h J+1)+
    modulus h J*localPrime h+J+512*h+localPrime h+cut+scheduleSize h+modulus h J+J*(512*h)+50

def space (work h J : ℕ) : ℕ := work+LightPascal.tableSize (J*(512*h))+(J*(512*h)+1)

def time (h J : ℕ) : ℕ :=
  LightNatPower.time J+LightDownsetSize.time (J*(512*h))+
    log2Time ((512*h)*localPrime h+1)+log2Time (LightBlockSourceBuild.endpointBound h J+1)+2000

/-- J, local width, local prime, cutoff, schedule size, original local
prime power, three-cell destination, and polynomial scratch. -/
def body (pPower pDownset pLog pSpan : ℕ) : Stmt :=
  .call pPower [v 4,v 0] 8 ;;
  .set 9 (v 0 *' v 1) ;;
  .call pDownset [v 9,v 3,v 7] 10 ;;
  .call pLog [v 1 *' v 2 +' k 1] 11 ;;
  .call pLog [v 9 *' (v 5 *' v 2) +' k 1] 12 ;;
  .call pSpan [v 0,v 9,v 10,v 8,v 11,v 12] 13 ;;
  .store (v 6) (v 10) ;;
  .store (v 6 +' k 1) (v 8) ;;
  .store (v 6 +' k 2) (v 13) ;;
  .set 0 (v 13)

structure Procs (P : Program) (pMain : ℕ) where
  pPower : ℕ
  pDownset : ℕ
  pLog : ℕ
  pSpan : ℕ
  pMax : ℕ
  pSetup : ℕ
  pBuild : ℕ
  pFill : ℕ
  pRow : ℕ
  pLinear : ℕ
  pPowers : ℕ
  pRank : ℕ
  pOffset : ℕ
  power : P[pPower]?=some LightNatPower.body
  downset : P[pDownset]?=some (LightDownsetSize.body pSetup pOffset)
  setup : LightSubsetSetup.Procs P pSetup pBuild pFill pRow pLinear pPowers pRank
  offset : P[pOffset]?=some LightSubsetOffset.body
  log : P[pLog]?=some log2Body
  span : P[pSpan]?=some (LightSourceControlsSpan.body pMax)
  maximum : P[pMax]?=some LightSourceControlsMax.body
  main : P[pMain]?=some (body pPower pDownset pLog pSpan)

variable {lim : Limits} {P : Program} {d : ℕ}

theorem Procs.meets {pMain : ℕ} (C : Procs P pMain)
    {μ : ℕ → ℤ} {h J cut dst work : ℕ}
    (hw : (lim.space : ℤ) ≤ lim.word) (hd : d+J*(512*h)+5 ≤ lim.depth)
    (hcut : cut ≤ J*(512*h)) (hdst : dst+3 ≤ work)
    (hspace : space work h J ≤ lim.space) (hword : (word h J cut : ℤ) ≤ lim.word) :
    Meets lim P pMain d [J,512*h,localPrime h,cut,scheduleSize h,modulus h J,dst,work]
      μ (time h J) (fun r ν => r=(SourceBandBankLayout.span h J cut : ℤ) ∧
        Seg ν dst (SourceControlLayout.values h J cut) ∧ Kept μ ν dst) := by
  have hall (x : ℕ) (hx : x ≤ word h J cut) : (x : ℤ) ≤ lim.word :=
    (Int.ofNat_le.mpr hx).trans hword
  have hsSpan := hall (spanWord h J cut) (by unfold word; omega)
  have hSpanAll (x : ℕ) (hx : x ≤ spanWord h J cut) : (x : ℤ) ≤ lim.word :=
    (Int.ofNat_le.mpr hx).trans hsSpan
  have hJ := hall J (by unfold word; omega)
  have hW := hall (J*(512*h)) (by unfold word; omega)
  have hWZ : (J : ℤ)*(512*(h : ℤ)) ≤ lim.word := by exact_mod_cast hW
  have hWnonneg : (0 : ℤ) ≤ (J : ℤ)*(512*(h : ℤ)) := by positivity
  have hL := hall (512*h) (by unfold word; omega)
  have hLP := hall (localPrime h) (by unfold word; omega)
  have hM := hall (modulus h J) (by unfold word; omega)
  have hT := hall (scheduleSize h) (by unfold word; omega)
  have hC := hall cut (by unfold word; omega)
  have hK := hSpanAll (downsetCap (J*(512*h)) cut) (by unfold spanWord SourceControlLayout.word; omega)
  have hS := hSpanAll (LightBlockSourceCatalog.count h J) (by unfold spanWord SourceControlLayout.word; omega)
  have hSpanNat : SourceBandBankLayout.span h J cut ≤ spanWord h J cut := by
    rw [← SourceControlLayout.span_eq]
    unfold spanWord SourceControlLayout.word
    omega
  have hSpan := hSpanAll (SourceBandBankLayout.span h J cut) hSpanNat
  have hPower := hall ((scheduleSize h+1)^(J+1)) (by unfold word; omega)
  have hDownset := hall ((J*(512*h)+1)*2^(J*(512*h)+1)) (by unfold word; omega)
  have hLogP := hall (2*((512*h)*localPrime h+1)+2) (by unfold word; omega)
  have hLogPZ : 2*((512*(h : ℤ))*(localPrime h : ℤ)+1)+2 ≤ lim.word := by exact_mod_cast hLogP
  have hLogE := hall (2*(LightBlockSourceBuild.endpointBound h J+1)+2) (by unfold word; omega)
  have hLogEZ : 2*((J*(512*h) : ℤ)*((modulus h J : ℤ)*(localPrime h : ℤ))+1)+2 ≤ lim.word := by
    simpa only [LightBlockSourceBuild.endpointBound,modulus,Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,Nat.cast_one] using hLogE
  have hMulP := hall ((512*h)*localPrime h) (by unfold word; omega)
  have hMulPZ : (512*(h : ℤ))*(localPrime h : ℤ) ≤ lim.word := by exact_mod_cast hMulP
  have hMulPNonneg : (0 : ℤ) ≤ (512*(h : ℤ))*(localPrime h : ℤ) := by positivity
  have hMP := hall (modulus h J*localPrime h) (by unfold word; omega)
  have hMPZ : (modulus h J : ℤ)*(localPrime h : ℤ) ≤ lim.word := by exact_mod_cast hMP
  have hMPNonneg : (0 : ℤ) ≤ (modulus h J : ℤ)*(localPrime h : ℤ) := by positivity
  have hEndpoint := hall (LightBlockSourceBuild.endpointBound h J) (by unfold word; omega)
  have hEndpointZ : (J*(512*h) : ℤ)*((modulus h J : ℤ)*(localPrime h : ℤ)) ≤ lim.word := by
    simpa only [LightBlockSourceBuild.endpointBound,modulus,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] using hEndpoint
  have hEndpointNonneg : (0 : ℤ) ≤ (J*(512*h) : ℤ)*((modulus h J : ℤ)*(localPrime h : ℤ)) := by positivity
  have hEndpointEq : (J*(512*h) : ℤ)*((modulus h J : ℤ)*(localPrime h : ℤ))+1 =
      ((LightBlockSourceBuild.endpointBound h J+1 : ℕ) : ℤ) := by
    simp [LightBlockSourceBuild.endpointBound,modulus]
  have hMPG : globalModulus h J*(localPrime h : ℤ) ≤ lim.word := by
    simpa only [modulus_cast] using hMPZ
  have hMPG0 : (0 : ℤ) ≤ globalModulus h J*(localPrime h : ℤ) := by
    simpa only [modulus_cast] using hMPNonneg
  have hEndpointG : (J*(512*h) : ℤ)*(globalModulus h J*(localPrime h : ℤ)) ≤ lim.word := by
    simpa only [modulus_cast] using hEndpointZ
  have hEndpointG0 : (0 : ℤ) ≤ (J*(512*h) : ℤ)*(globalModulus h J*(localPrime h : ℤ)) := by
    simpa only [modulus_cast] using hEndpointNonneg
  have hLogEG : 2*((J*(512*h) : ℤ)*(globalModulus h J*(localPrime h : ℤ))+1)+2 ≤ lim.word := by
    simpa only [modulus_cast] using hLogEZ
  have hEndpointEqG : (J*(512*h) : ℤ)*(globalModulus h J*(localPrime h : ℤ))+1 =
      ((LightBlockSourceBuild.endpointBound h J+1 : ℕ) : ℤ) := by
    simpa only [modulus_cast] using hEndpointEq
  have hhead : dst+3 ≤ lim.space := by unfold space at hspace; omega
  apply Meets.of_body C.main
  unfold body time
  have hpowCall := LightNatPower.bounded_meets (d := d+1) C.power μ hJ hPower
  (focus
    (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
    first | refine Ends.callToThen (hpowCall _ (by omega)) ?_ ?_ ?_ ?_ | refine Ends.callToThen (hpowCall) ?_ ?_ ?_ ?_
    on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] <;> first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega)))
    on_goal -1 => omega
    on_goal -1 => (focus
                    try have := Std.space_le (by assumption)
                    try have := Std.const_le (by assumption)
                    simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
    on_goal -1 => (rintro rS ν₁ ⟨hrS,hν₁⟩ <;> try with_unfolding_none refine Ends.skip ?_))
  subst ν₁
  have hrS' : rS=(LightBlockSourceCatalog.count h J : ℤ) := hrS
  (focus
    (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
    refine Ends.setToThen (J*(512*h) : ℕ) ?_ ?_ ?_
    on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] <;> first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega)))
    on_goal -1 => (focus
                    try have := Std.space_le (by assumption)
                    try have := Std.const_le (by assumption)
                    simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
    try with_unfolding_none refine Ends.skip ?_)
  have hsizeCall := LightDownsetSize.meets (d := d+1) (μ := μ) C.downset C.setup C.offset
    hw hspace hDownset hcut (by omega)
  (focus
    (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
    first | refine Ends.callToThen (hsizeCall _ (by omega)) ?_ ?_ ?_ ?_ | refine Ends.callToThen (hsizeCall) ?_ ?_ ?_ ?_
    on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] <;> first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega)))
    on_goal -1 => omega
    on_goal -1 => (focus
                    try have := Std.space_le (by assumption)
                    try have := Std.const_le (by assumption)
                    simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
    on_goal -1 => (rintro rK ν₂ ⟨hrK,kept⟩ <;> try with_unfolding_none refine Ends.skip ?_))
  have hlogCall₁ := log2_meets (d := d+1) C.log ν₂ hLogP
  (focus
    (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
    first | refine Ends.callToThen (hlogCall₁ _ (by omega)) ?_ ?_ ?_ ?_ | refine Ends.callToThen (hlogCall₁) ?_ ?_ ?_ ?_
    on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] <;> first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega)))
    on_goal -1 => omega
    on_goal -1 => (focus
                    try have := Std.space_le (by assumption)
                    try have := Std.const_le (by assumption)
                    simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
    on_goal -1 => (rintro rLogP ν₃ ⟨hrLogP,hν₃⟩ <;> try with_unfolding_none refine Ends.skip ?_))
  subst ν₃
  have hlogCall₂ := log2_meets (d := d+1) C.log ν₂ hLogE
  (focus
    (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
    first | refine Ends.callToThen (hlogCall₂ _ (by omega)) ?_ ?_ ?_ ?_ | refine Ends.callToThen (hlogCall₂) ?_ ?_ ?_ ?_
    on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hEndpointEqG] <;> first | omega | (ring_nf; omega)) | omega | (simp [hEndpointEqG] <;> first | omega | (ring_nf; omega)))
    on_goal -1 => omega
    on_goal -1 => (focus
                    try have := Std.space_le (by assumption)
                    try have := Std.const_le (by assumption)
                    simp [Limits.Addr, abs_le, -abs_mul, hEndpointEqG] <;> omega)
    on_goal -1 => (rintro rLogE ν₄ ⟨hrLogE,hν₄⟩ <;> try with_unfolding_none refine Ends.skip ?_))
  subst ν₄
  have hspanCall := LightSourceControlsSpan.meets (d := d+1) C.span C.maximum ν₂ (by omega) hsSpan
  (focus
    (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
    first | refine Ends.callToThen (hspanCall _ (by omega)) ?_ ?_ ?_ ?_ | refine Ends.callToThen (hspanCall) ?_ ?_ ?_ ?_
    on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hrK,hrS',hrLogP,hrLogE,spanWord] <;> first | omega | (ring_nf; omega)) | omega | (simp [hrK,hrS',hrLogP,hrLogE,spanWord] <;> first | omega | (ring_nf; omega)))
    on_goal -1 => omega
    on_goal -1 => (focus
                    try have := Std.space_le (by assumption)
                    try have := Std.const_le (by assumption)
                    simp [Limits.Addr, abs_le, -abs_mul, hrK,hrS',hrLogP,hrLogE,spanWord] <;> omega)
    on_goal -1 => (rintro rSpan ν₅ ⟨hrSpan,hν₅⟩ <;> try with_unfolding_none refine Ends.skip ?_))
  subst ν₅
  have hrSpan' : rSpan=(SourceBandBankLayout.span h J cut : ℤ) := by
    rw [← SourceControlLayout.span_eq]
    exact hrSpan
  (focus
    (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
    refine Ends.storeToThen (dst) (downsetCap (J*(512*h)) cut : ℕ) ?_ ?_ ?_
    on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hrK] <;> first | omega | (ring_nf; omega)) | omega | (simp [hrK] <;> first | omega | (ring_nf; omega)))
    on_goal -1 => (focus
                    try have := Std.space_le (by assumption)
                    try have := Std.const_le (by assumption)
                    simp [Limits.Addr, abs_le, -abs_mul, hrK] <;> omega)
    try with_unfolding_none refine Ends.skip ?_)
  (focus
    (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
    refine Ends.storeToThen (dst+1) (LightBlockSourceCatalog.count h J : ℕ) ?_ ?_ ?_
    on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hrS'] <;> first | omega | (ring_nf; omega)) | omega | (simp [hrS'] <;> first | omega | (ring_nf; omega)))
    on_goal -1 => (focus
                    try have := Std.space_le (by assumption)
                    try have := Std.const_le (by assumption)
                    simp [Limits.Addr, abs_le, -abs_mul, hrS'] <;> omega)
    try with_unfolding_none refine Ends.skip ?_)
  (focus
    (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
    refine Ends.storeToThen (dst+2) (SourceBandBankLayout.span h J cut : ℕ) ?_ ?_ ?_
    on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hrSpan'] <;> first | omega | (ring_nf; omega)) | omega | (simp [hrSpan'] <;> first | omega | (ring_nf; omega)))
    on_goal -1 => (focus
                    try have := Std.space_le (by assumption)
                    try have := Std.const_le (by assumption)
                    simp [Limits.Addr, abs_le, -abs_mul, hrSpan'] <;> omega)
    try with_unfolding_none refine Ends.skip ?_)
  (focus
    (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
    refine Ends.setToThen (SourceBandBankLayout.span h J cut : ℕ) ?_ ?_ ?_
    on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hrSpan'] <;> first | omega | (ring_nf; omega)) | omega | (simp [hrSpan'] <;> first | omega | (ring_nf; omega)))
    on_goal -1 => (focus
                    try have := Std.space_le (by assumption)
                    try have := Std.const_le (by assumption)
                    simp [Limits.Addr, abs_le, -abs_mul, hrSpan'] <;> omega)
    try with_unfolding_none refine Ends.skip ?_)
  dsimp only
  refine ⟨rfl,?_,?_⟩
  · intro i hi
    have hi' : i < 3 := by simpa [SourceControlLayout.values] using hi
    interval_cases i <;> simp [SourceControlLayout.values]
  · intro a ha
    rw [Function.update_of_ne (by omega),Function.update_of_ne (by omega),Function.update_of_ne (by omega)]
    exact kept a (by omega)

end ThreeSum.LightSourceControls
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/


