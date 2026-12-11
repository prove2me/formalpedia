-- Prove2me | Definitions.hex_96.hex_a2.Def_ThreeSumFull17fix4r
-- name    : ThreeSumFull17fix4r
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-11T04:11:15.472893+00:00
-- url     : https://prove2.me/theorems/96a2d088-104d-5ea5-8288-055be060cbe2
-- title:
--   ThreeSumFull17fix4r
-- statement:
--   ThreeSumFull17fix4r is the next chunk in the ThreeSum development, following the published ThreeSumFull16fix4b chunk. It continues the argument, importing only the published predecessor chunk, with no prelude or macro registration.

import Definitions.hex_c3.hex_23.Def_ThreeSumFull16fix4b
import Mathlib

set_option autoImplicit false

section
/-! unit: Submission.ThreeSum.LightSourceControls (from Submission/Submission/ThreeSum/LightSourceControls.lean) -/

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
  (Stmt.seq (
  .call pPower [v 4,v 0] 8 ) (Stmt.seq (
  .set 9 ((Expr.op Op.mul (v 0 ) ( v 1))) ) (Stmt.seq (
  .call pDownset [v 9,v 3,v 7] 10 ) (Stmt.seq (
  .call pLog [(Expr.op Op.add ((Expr.op Op.mul (v 1 ) ( v 2)) ) ( k 1))] 11 ) (Stmt.seq (
  .call pLog [(Expr.op Op.add ((Expr.op Op.mul (v 9 ) ( ((Expr.op Op.mul (v 5 ) ( v 2))))) ) ( k 1))] 12 ) (Stmt.seq (
  .call pSpan [v 0,v 9,v 10,v 8,v 11,v 12] 13 ) (Stmt.seq (
  .store (v 6) (v 10) ) (Stmt.seq (
  .store ((Expr.op Op.add (v 6 ) ( k 1))) (v 8) ) (Stmt.seq (
  .store ((Expr.op Op.add (v 6 ) ( k 2))) (v 13) ) (
  .set 0 (v 13)
))))))))))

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
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      first
        | refine Ends.callToThen (hpowCall _ (by omega)) ?_ ?_ ?_ ?_
        | refine Ends.callToThen hpowCall ?_ ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => omega
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
      on_goal -1 => (rintro rS ν₁ ⟨hrS,hν₁⟩; try with_unfolding_none refine Ends.skip ?_))
  subst ν₁
  have hrS' : rS=(LightBlockSourceCatalog.count h J : ℤ) := hrS
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.setToThen (J*(512*h) : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
  have hsizeCall := LightDownsetSize.meets (d := d+1) (μ := μ) C.downset C.setup C.offset
    hw hspace hDownset hcut (by omega)
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      first
        | refine Ends.callToThen (hsizeCall _ (by omega)) ?_ ?_ ?_ ?_
        | refine Ends.callToThen hsizeCall ?_ ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => omega
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
      on_goal -1 => (rintro rK ν₂ ⟨hrK,kept⟩; try with_unfolding_none refine Ends.skip ?_))
  have hlogCall₁ := log2_meets (d := d+1) C.log ν₂ hLogP
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      first
        | refine Ends.callToThen (hlogCall₁ _ (by omega)) ?_ ?_ ?_ ?_
        | refine Ends.callToThen hlogCall₁ ?_ ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => omega
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
      on_goal -1 => (rintro rLogP ν₃ ⟨hrLogP,hν₃⟩; try with_unfolding_none refine Ends.skip ?_))
  subst ν₃
  have hlogCall₂ := log2_meets (d := d+1) C.log ν₂ hLogE
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      first
        | refine Ends.callToThen (hlogCall₂ _ (by omega)) ?_ ?_ ?_ ?_
        | refine Ends.callToThen hlogCall₂ ?_ ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hEndpointEqG, ]; first | omega | (ring_nf; omega)) | omega | (simp [hEndpointEqG] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => omega
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, hEndpointEqG] <;> omega)
      on_goal -1 => (rintro rLogE ν₄ ⟨hrLogE,hν₄⟩; try with_unfolding_none refine Ends.skip ?_))
  subst ν₄
  have hspanCall := LightSourceControlsSpan.meets (d := d+1) C.span C.maximum ν₂ (by omega) hsSpan
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      first
        | refine Ends.callToThen (hspanCall _ (by omega)) ?_ ?_ ?_ ?_
        | refine Ends.callToThen hspanCall ?_ ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hrK, hrS', hrLogP, hrLogE, spanWord, ]; first | omega | (ring_nf; omega)) | omega | (simp [hrK, hrS', hrLogP, hrLogE, spanWord] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => omega
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, hrK, hrS', hrLogP, hrLogE, spanWord] <;> omega)
      on_goal -1 => (rintro rSpan ν₅ ⟨hrSpan,hν₅⟩; try with_unfolding_none refine Ends.skip ?_))
  subst ν₅
  have hrSpan' : rSpan=(SourceBandBankLayout.span h J cut : ℤ) := by
    rw [← SourceControlLayout.span_eq]
    exact hrSpan
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.storeToThen dst (downsetCap (J*(512*h)) cut : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hrK, ]; first | omega | (ring_nf; omega)) | omega | (simp [hrK] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, hrK] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.storeToThen (dst+1) (LightBlockSourceCatalog.count h J : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hrS', ]; first | omega | (ring_nf; omega)) | omega | (simp [hrS'] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, hrS'] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.storeToThen (dst+2) (SourceBandBankLayout.span h J cut : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hrSpan', ]; first | omega | (ring_nf; omega)) | omega | (simp [hrSpan'] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, hrSpan'] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.setToThen (SourceBandBankLayout.span h J cut : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hrSpan', ]; first | omega | (ring_nf; omega)) | omega | (simp [hrSpan'] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, hrSpan'] <;> omega)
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
end

section
/-! unit: Submission.ThreeSum.LightSourceControlsProgram (from Submission/Submission/ThreeSum/LightSourceControlsProgram.lean) -/

/-! # Closed source-dimension control program -/

namespace ThreeSum.LightSourceControlsProgram

open Light

def program : Program := LightDownsetSize.program ++
  [LightNatPower.body,log2Body,LightSourceControlsMax.body,
    LightSourceControlsSpan.body 11,LightSourceControls.body 9 0 10 12]

def programProcs : LightSourceControls.Procs program 13 :=
  ⟨9,0,10,12,11,1,2,3,4,5,6,7,8,rfl,rfl,
    ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,rfl,rfl,rfl,rfl,rfl⟩

theorem program_length : program.length=14 := rfl

end ThreeSum.LightSourceControlsProgram
end

section
/-! unit: Submission.ThreeSum.LightSourceBandHost (from Submission/Submission/ThreeSum/LightSourceBandHost.lean) -/

/-!
# Original normalized source arrays to the complete shared source-bank host

The first call reads physical normalized headers and the selected offset,
and constructs the retained histograms and original-position buckets once.
The second call constructs one occurrence table and all common-band source
banks. The complete host assumes no precomputed source histogram or stage.
-/

namespace ThreeSum.LightSourceBandHost

open Light GlobalEncoding BlockSourceEncoding LocalCoverBounds SubsetAddress

set_option maxHeartbeats 3500000
set_option maxRecDepth 16000

def occurrenceBase (base NL NR g h J : ℕ) : ℕ :=
  SourceBandPairData.next base NL NR g (modulus h J)

def bankHeader (base NL NR g h J : ℕ) : ℕ :=
  occurrenceBase base NL NR g h J+LightBlockSourceCatalog.count h J*J

def finish (base NL NR g h J cut : ℕ) : ℕ :=
  SourceBandBankData.finish (bankHeader base NL NR g h J) NL NR g h J cut

def space (base NL NR g p h J cut U D : ℕ) : ℕ :=
  max (LightSourceBandPair.space base NL NR g p (modulus h J) U D)
    (LightSourceBandBanks.space (bankHeader base NL NR g h J) NL NR g h J cut)

def word (NL NR g p h J U D : ℕ) : ℕ :=
  max (LightSourceBandPair.word NL NR g p (modulus h J) U D)
    (LightSourceBandBanks.word NL NR h J)

def time (NL NR g p h J cut U D : ℕ) : ℕ :=
  LightSourceBandPair.time NL NR g p (modulus h J) U D+
    LightSourceBandBanks.time NL NR g h J cut+500

/-- J,L,h,local prime/cap,cut,modulus,cover arrays, original source value and
endpoint pointers,g,selected original prime,offset cell,free pointer,and
the ordinary compact-capacity/occurrence-count/schedule-size/band-stride controls. -/
def body (pPair pBanks : ℕ) : Stmt :=
  (Stmt.seq (
  .call pPair [v 11,v 12,v 13,v 14,v 15,v 16,v 6,v 17,v 18] 23 ) (Stmt.seq (
  .set 24 ((Expr.op Op.add (v 23 ) ( (Expr.op Op.mul (v 20 ) ( v 0))))) ) (Stmt.seq (
  .call pBanks [v 0,v 1,v 2,v 3,v 4,v 5,v 6,v 23,v 7,v 8,v 9,v 10,v 18,v 24,
    v 19,v 20,v 21,v 22] 25 ) (
  .set 0 (v 25)
))))

structure Procs (P : Program) (pMain : ℕ) where
  pPair : ℕ
  pBanks : ℕ
  pair : LightSourceBandPair.Procs P pPair
  banks : LightSourceBandBanks.Procs P pBanks
  main : P[pMain]?=some (body pPair pBanks)

variable {lim : Limits} {P : Program} {d : ℕ}

theorem Procs.meets {pMain : ℕ} (C : Procs P pMain)
    {μ : ℕ → ℤ} {srcL headL srcR headR shiftCell base NL NR g p h J cut U D maps candidates histL histR : ℕ}
    {shift : ℤ} (fL fR : ℕ → ℤ)
    (hw : (lim.space : ℤ) ≤ lim.word) (hd : d+J*(512*h)+15 ≤ lim.depth)
    (hg : 0 < g) (hp : 0 < p) (hcut : cut ≤ J*(512*h))
    (hsrcL : srcL+NL ≤ base) (hsrcR : srcR+NR ≤ base)
    (hheadL : headL+2 ≤ base) (hheadR : headR+2 ≤ base) (hshiftCell : shiftCell < base)
    (hmaps : maps+2*(512*h)*scheduleSize h ≤ base)
    (hcandidates : candidates+scheduleSize h ≤ base)
    (hleft : histL+LightLocalCoverSchedule.rows h*localPrime h ≤ base)
    (hright : histR+LightLocalCoverSchedule.rows h*localPrime h ≤ base)
    (hspace : space base NL NR g p h J cut U D ≤ lim.space)
    (hword : (word NL NR g p h J U D : ℤ) ≤ lim.word)
    (hshift : |shift| ≤ (D : ℤ))
    (hlenL : μ headL=(NL : ℤ)) (hlenR : μ headR=(NR : ℤ))
    (hcountL : μ (headL+1)=(BandPartition.size NL g : ℤ))
    (hcountR : μ (headR+1)=(BandPartition.size NR g : ℤ)) (hshiftRead : μ shiftCell=shift)
    (hreadL : ∀ j < NL, μ (srcL+j)=fL j) (hreadR : ∀ j < NR, μ (srcR+j)=fR j)
    (hvaluesL : ∀ j < NL, |fL j| ≤ (U : ℤ)) (hvaluesR : ∀ j < NR, |fR j| ≤ (U : ℤ))
    (hcover : BlockSourceCoverInput.Input μ h maps candidates histL histR) :
    Meets lim P pMain d
      [J,512*h,h,localPrime h,localBucketCap h,cut,modulus h J,maps,candidates,histL,histR,
        srcL,headL,srcR,headR,g,p,shiftCell,base,downsetCap (J*(512*h)) cut,
        LightBlockSourceCatalog.count h J,scheduleSize h,SourceBandBankLayout.span h J cut]
      μ (time NL NR g p h J cut U D) (fun r ν =>
        r=(finish base NL NR g h J cut : ℤ) ∧
        SourceBandPairData.Stored ν fL fR base NL NR g p (modulus h J) shift ∧
        SourceBandBankData.Stored ν fL fR (bankHeader base NL NR g h J) NL NR g h J cut
          (occurrenceBase base NL NR g h J) (p : ℤ) shift ∧ Kept μ ν base) := by
  have hm := modulus_pos h J
  have hsPair : LightSourceBandPair.space base NL NR g p (modulus h J) U D ≤ lim.space :=
    (le_max_left _ _).trans hspace
  have hsBanks : LightSourceBandBanks.space (bankHeader base NL NR g h J) NL NR g h J cut ≤ lim.space :=
    (le_max_right _ _).trans hspace
  have hwPair : (LightSourceBandPair.word NL NR g p (modulus h J) U D : ℤ) ≤ lim.word :=
    (Int.ofNat_le.mpr (le_max_left _ _)).trans hword
  have hwBanks : (LightSourceBandBanks.word NL NR h J : ℤ) ≤ lim.word :=
    (Int.ofNat_le.mpr (le_max_right _ _)).trans hword
  have hsDigits := (le_max_left _ _).trans hsBanks
  have hsEnd : finish base NL NR g h J cut ≤ lim.space := by
    unfold LightOutputDecodeDigits.space at hsDigits
    unfold finish
    omega
  have hheader : bankHeader base NL NR g h J+5 ≤ finish base NL NR g h J cut := Nat.le_add_right _ _
  have hprod : (LightBlockSourceCatalog.count h J : ℤ)*(J : ℤ) ≤ lim.word :=
    (by exact_mod_cast (show LightBlockSourceCatalog.count h J*J ≤ lim.space by
      unfold bankHeader at hheader; omega) :
      (LightBlockSourceCatalog.count h J : ℤ)*(J : ℤ) ≤ lim.space).trans hw
  have hprodNonneg : (0 : ℤ) ≤ (LightBlockSourceCatalog.count h J : ℤ)*(J : ℤ) := by positivity
  have hheaderAddr : (occurrenceBase base NL NR g h J : ℤ)+
      (LightBlockSourceCatalog.count h J : ℤ)*(J : ℤ) ≤ lim.word :=
    (by exact_mod_cast (show bankHeader base NL NR g h J ≤ lim.space by omega) :
      (occurrenceBase base NL NR g h J : ℤ)+(LightBlockSourceCatalog.count h J : ℤ)*(J : ℤ) ≤ lim.space).trans hw
  have ho := SourceBandPairData.ordered base NL NR g (modulus h J)
  have hbaseOcc : base ≤ occurrenceBase base NL NR g h J := by
    unfold SourceBandPairData.leftBase at ho
    change base ≤ SourceBandPairData.next base NL NR g (modulus h J)
    omega
  apply Meets.of_body C.main
  unfold body time
  have hrunPair := C.pair.meets (d := d+1) (μ := μ) (srcL := srcL) (headL := headL)
    (srcR := srcR) (headR := headR) (shiftCell := shiftCell) (base := base)
    (NL := NL) (NR := NR) (g := g) (p := p) (m := modulus h J) (U := U) (D := D) (shift := shift)
    fL fR hw (by omega) hg hp hm hsrcL hsrcR hheadL hheadR hshiftCell hsPair hwPair hshift
    hlenL hlenR hcountL hcountR hshiftRead hreadL hreadR hvaluesL hvaluesR
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      first
        | refine Ends.callToThen (hrunPair _ (by omega)) ?_ ?_ ?_ ?_
        | refine Ends.callToThen hrunPair ?_ ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => omega
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
      on_goal -1 => (rintro rPair ν₁ ⟨hrPair,pairData,keptPair⟩; try with_unfolding_none refine Ends.skip ?_))
  have hrPair' : rPair=(occurrenceBase base NL NR g h J : ℤ) := hrPair
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.setToThen (bankHeader base NL NR g h J : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, bankHeader, hrPair', ]; first | omega | (ring_nf; omega)) | omega | (simp [bankHeader, hrPair'] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, bankHeader, hrPair'] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
  have cover₁ := hcover.of_kept keptPair hmaps hcandidates hleft hright
  have hrunBanks := C.banks.meets (d := d+1) (μ := ν₁) (base := bankHeader base NL NR g h J)
    (occ := occurrenceBase base NL NR g h J) pairData hw (by omega) hg hcut le_rfl le_rfl
    (hmaps.trans hbaseOcc) (hcandidates.trans hbaseOcc) (hleft.trans hbaseOcc) (hright.trans hbaseOcc)
    hsBanks hwBanks cover₁
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      first
        | refine Ends.callToThen (hrunBanks _ (by omega)) ?_ ?_ ?_ ?_
        | refine Ends.callToThen hrunBanks ?_ ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hrPair', ]; first | omega | (ring_nf; omega)) | omega | (simp [hrPair'] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => omega
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, hrPair'] <;> omega)
      on_goal -1 => (rintro rBanks ν₂ ⟨hrBanks,bankData,keptBanks⟩; try with_unfolding_none refine Ends.skip ?_))
  have hrBanks' : rBanks=(finish base NL NR g h J cut : ℤ) := hrBanks
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.setToThen (finish base NL NR g h J cut : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hrBanks', ]; first | omega | (ring_nf; omega)) | omega | (simp [hrBanks'] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, hrBanks'] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
  exact ⟨rfl,pairData.of_kept hm keptBanks le_rfl,bankData,
    fun a ha => (keptBanks a (by omega)).trans (keptPair a ha)⟩

end ThreeSum.LightSourceBandHost
end

section
/-! unit: Submission.ThreeSum.LightSourceBandHostProgram (from Submission/Submission/ThreeSum/LightSourceBandHostProgram.lean) -/

/-! # Closed original-array-to-shared-source-bank program -/

namespace ThreeSum.LightSourceBandHostProgram

open Light

def program : Program := LightSourceBandBanksProgram.program ++
  [LightSourceBucketOriginal.body 51 56,LightSourceHistogram.body 52 54,
    LightSourceResidues.body 53,emodBody,LightHistogram.histogramBody 55,fillBody,
    LightSourceBucketFromHistogram.body 57 58,LightSourceBucketOffsets.body,LightSourceBucketScatter.body,
    LightSourceBandStep.body 50,LightSourceBandBatch.body 59,LightSmallDivide.body,
    LightSourceBandSetup.body 61 60,LightSourceBandPair.body 62 55,LightSourceBandHost.body 63 49]

def sourceProcs : LightBlockSourceRetainedHost.Procs program 0 :=
  ⟨1,2,3,4,5,22,rfl,rfl,rfl,rfl,
    ⟨6,12,⟨7,8,9,10,11,rfl,rfl,rfl,rfl,rfl,rfl⟩,
      ⟨13,⟨14,15,16,17,rfl,rfl,rfl,⟨18,19,20,21,rfl,rfl,rfl,rfl,rfl⟩,rfl⟩,rfl⟩,rfl⟩,
    ⟨23,24,25,rfl,rfl,
      ⟨26,27,28,40,29,30,31,32,33,34,35,36,37,38,39,
        rfl,rfl,rfl,rfl,rfl,rfl,rfl,⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,rfl,rfl⟩,rfl⟩,rfl⟩

def batchProcs : LightBlockSourceBatch.Procs program 42 := ⟨41,⟨0,sourceProcs,rfl⟩,rfl⟩

def banksProcs : LightSourceBandBanks.Procs program 49 :=
  ⟨46,47,48,45,rfl,rfl,rfl,⟨44,⟨43,42,rfl,batchProcs,rfl⟩,rfl⟩,rfl⟩

def originalProcs : LightSourceBucketOriginal.Procs program 50 :=
  ⟨51,56,⟨52,53,54,55,rfl,rfl,rfl,rfl,rfl⟩,⟨57,58,rfl,rfl,rfl⟩,rfl⟩

def setupProcs : LightSourceBandSetup.Procs program 62 :=
  ⟨61,60,rfl,⟨59,⟨50,originalProcs,rfl⟩,rfl⟩,rfl⟩

def pairProcs : LightSourceBandPair.Procs program 63 := ⟨62,55,setupProcs,rfl,rfl⟩

def programProcs : LightSourceBandHost.Procs program 64 := ⟨63,49,pairProcs,banksProcs,rfl⟩

theorem program_length : program.length=65 := rfl

end ThreeSum.LightSourceBandHostProgram
end

section
/-! unit: Submission.ThreeSum.SourceBandHostCosts (from Submission/Submission/ThreeSum/SourceBandHostCosts.lean) -/

/-! # Finite resource charge of the actual original-array source host -/

namespace ThreeSum.SourceBandHostCosts

open Scales TrimScales StageBounds CostLedger BandScales

theorem time_le_encoderCount {NL NR n p U D : ℕ} (hn : 0 < n) (hNL : NL ≤ n) (hNR : NR ≤ n) :
    LightSourceBandHost.time NL NR (bandSize n) p
      (microHalf (inputBits n)) (blockCount (inputBits n)) (mu n) U D ≤
      (LightBlockSourceCatalogProgram.factor (microHalf (inputBits n)) (blockCount (inputBits n))*(256*mu n+2)+
        2032*(Nat.log 2 (U+1)+Nat.log 2 (p+D+1)+1)+5205)*encoderCount n+4859 := by
  have hp := SourceBandPairCosts.time_le_encoderCount (p := p) (U := U) (D := D) hn hNL hNR
  have hb := SourceBandBanksCosts.time_le_encoderCount hn hNL hNR
  unfold LightSourceBandHost.time
  nlinarith

theorem scheduleCount_le_encoderCount {n : ℕ} (hn : 0 < n) : scheduleCount n ≤ encoderCount n := by
  have hf : 0 < fullOutputs n :=
    (typedOutputs_pos n).trans_le (SourceBandCosts.typedOutputs_le_fullOutputs n)
  have hs : scheduleCount n ≤ tableCount n := Nat.le_mul_of_pos_right _ hf
  exact hs.trans (SourceBandPairCosts.tableCount_le_encoderCount hn)

theorem occurrenceRows_le_encoderCount {n : ℕ} (hn : 0 < n) :
    LightBlockSourceCatalog.count (microHalf (inputBits n)) (blockCount (inputBits n))*blockCount (inputBits n) ≤
      blockCount (inputBits n)*encoderCount n := by
  rw [BlockSourceCatalogCosts.count_eq_scheduleCount]
  have h := Nat.mul_le_mul_right (blockCount (inputBits n)) (scheduleCount_le_encoderCount hn)
  simpa only [Nat.mul_comm] using h

theorem bankHeader_le_encoderCount {base NL NR n : ℕ} (hn : 0 < n) (hNL : NL ≤ n) (hNR : NR ≤ n) :
    LightSourceBandHost.bankHeader base NL NR (bandSize n)
      (microHalf (inputBits n)) (blockCount (inputBits n)) ≤
      base+(29+blockCount (inputBits n))*encoderCount n+9 := by
  have hp := SourceBandPairCosts.next_le_encoderCount (base := base) hn hNL hNR
  have hr := occurrenceRows_le_encoderCount hn
  unfold LightSourceBandHost.bankHeader LightSourceBandHost.occurrenceBase
  nlinarith

theorem finish_le_encoderCount {base NL NR n : ℕ} (hn : 0 < n) (hNL : NL ≤ n) (hNR : NR ≤ n) :
    LightSourceBandHost.finish base NL NR (bandSize n)
      (microHalf (inputBits n)) (blockCount (inputBits n)) (mu n) ≤
      base+(29+blockCount (inputBits n)+SourceBandBanksCosts.storageFactor n)*encoderCount n+14 := by
  have hh := bankHeader_le_encoderCount (base := base) hn hNL hNR
  have hb := SourceBandBanksCosts.finish_le_encoderCount
    (base := LightSourceBandHost.bankHeader base NL NR (bandSize n)
      (microHalf (inputBits n)) (blockCount (inputBits n))) hNL hNR
  unfold LightSourceBandHost.finish
  nlinarith

theorem space_le_encoderCount {base NL NR n p U D : ℕ} (hn : 0 < n) (hNL : NL ≤ n) (hNR : NR ≤ n) :
    LightSourceBandHost.space base NL NR (bandSize n) p
      (microHalf (inputBits n)) (blockCount (inputBits n)) (mu n) U D ≤
      base+(29+blockCount (inputBits n)+SourceBandBanksCosts.storageFactor n)*encoderCount n+
        Nat.log 2 (scheduleCount n+1)+
        max (Nat.log 2 (U+1)+2) (Nat.log 2 (p+D+1)+2)+16 := by
  have hp := SourceBandPairCosts.next_le_encoderCount (base := base) hn hNL hNR
  have hh := bankHeader_le_encoderCount (base := base) hn hNL hNR
  have hb := SourceBandBanksCosts.space_le_encoderCount
    (base := LightSourceBandHost.bankHeader base NL NR (bandSize n)
      (microHalf (inputBits n)) (blockCount (inputBits n))) hn hNL hNR
  unfold LightSourceBandHost.space
  apply max_le
  · unfold LightSourceBandPair.space LightSourceResidues.space
    nlinarith
  · have hm : 0 ≤ max (Nat.log 2 (U+1)+2) (Nat.log 2 (p+D+1)+2) := Nat.zero_le _
    nlinarith only [hh,hb,hm]

end ThreeSum.SourceBandHostCosts
end

section
/-! unit: Submission.ThreeSum.LightSourceControlsHost (from Submission/Submission/ThreeSum/LightSourceControlsHost.lean) -/

/-!
# Shared source construction with its size controls computed by the program

Three persistent control cells precede the complete source host. The
capacity initializer's polynomial scratch is reclaimed by the source host.
Occurrence count, compact capacity, and bank stride are read from the
constructed cells or the initializer result, never supplied as arguments.
-/

namespace ThreeSum.LightSourceControlsHost

open Light GlobalEncoding BlockSourceEncoding LocalCoverBounds SubsetAddress

set_option maxHeartbeats 3500000
set_option maxRecDepth 16000

def sourceBase (base : ℕ) : ℕ := base+3

def finish (base NL NR g h J cut : ℕ) : ℕ :=
  LightSourceBandHost.finish (sourceBase base) NL NR g h J cut

def space (base NL NR g p h J cut U D : ℕ) : ℕ :=
  max (LightSourceControls.space (sourceBase base) h J)
    (LightSourceBandHost.space (sourceBase base) NL NR g p h J cut U D)

def word (NL NR g p h J cut U D : ℕ) : ℕ :=
  max (LightSourceControls.word h J cut) (LightSourceBandHost.word NL NR g p h J U D)

def time (NL NR g p h J cut U D : ℕ) : ℕ :=
  LightSourceControls.time h J+LightSourceBandHost.time NL NR g p h J cut U D+500

/-- The source host's original inputs and local schedule size; none of
the occurrence count, compact capacity, or bank span is an input. -/
def body (pControls pSource : ℕ) : Stmt :=
  (Stmt.seq (
  .set 20 ((Expr.op Op.add (v 18 ) ( k 3))) ) (Stmt.seq (
  .call pControls [v 0,v 1,v 3,v 5,v 19,v 6,v 18,v 20] 21 ) (Stmt.seq (
  .set 22 (M (v 18)) ) (Stmt.seq (
  .set 23 (M ((Expr.op Op.add (v 18 ) ( k 1)))) ) (Stmt.seq (
  .call pSource [v 0,v 1,v 2,v 3,v 4,v 5,v 6,v 7,v 8,v 9,v 10,
    v 11,v 12,v 13,v 14,v 15,v 16,v 17,v 20,v 22,v 23,v 19,v 21] 24 ) (
  .set 0 (v 24)
))))))

structure Procs (P : Program) (pMain : ℕ) where
  pControls : ℕ
  pSource : ℕ
  controls : LightSourceControls.Procs P pControls
  source : LightSourceBandHost.Procs P pSource
  main : P[pMain]?=some (body pControls pSource)

variable {lim : Limits} {P : Program} {d : ℕ}

theorem Procs.meets {pMain : ℕ} (C : Procs P pMain)
    {μ : ℕ → ℤ} {srcL headL srcR headR shiftCell base NL NR g p h J cut U D maps candidates histL histR : ℕ}
    {shift : ℤ} (fL fR : ℕ → ℤ)
    (hw : (lim.space : ℤ) ≤ lim.word) (hd : d+J*(512*h)+16 ≤ lim.depth)
    (hg : 0 < g) (hp : 0 < p) (hcut : cut ≤ J*(512*h))
    (hsrcL : srcL+NL ≤ base) (hsrcR : srcR+NR ≤ base)
    (hheadL : headL+2 ≤ base) (hheadR : headR+2 ≤ base) (hshiftCell : shiftCell < base)
    (hmaps : maps+2*(512*h)*scheduleSize h ≤ base)
    (hcandidates : candidates+scheduleSize h ≤ base)
    (hleft : histL+LightLocalCoverSchedule.rows h*localPrime h ≤ base)
    (hright : histR+LightLocalCoverSchedule.rows h*localPrime h ≤ base)
    (hspace : space base NL NR g p h J cut U D ≤ lim.space)
    (hword : (word NL NR g p h J cut U D : ℤ) ≤ lim.word)
    (hshift : |shift| ≤ (D : ℤ))
    (hlenL : μ headL=(NL : ℤ)) (hlenR : μ headR=(NR : ℤ))
    (hcountL : μ (headL+1)=(BandPartition.size NL g : ℤ))
    (hcountR : μ (headR+1)=(BandPartition.size NR g : ℤ)) (hshiftRead : μ shiftCell=shift)
    (hreadL : ∀ j < NL, μ (srcL+j)=fL j) (hreadR : ∀ j < NR, μ (srcR+j)=fR j)
    (hvaluesL : ∀ j < NL, |fL j| ≤ (U : ℤ)) (hvaluesR : ∀ j < NR, |fR j| ≤ (U : ℤ))
    (hcover : BlockSourceCoverInput.Input μ h maps candidates histL histR) :
    Meets lim P pMain d
      [J,512*h,h,localPrime h,localBucketCap h,cut,modulus h J,maps,candidates,histL,histR,
        srcL,headL,srcR,headR,g,p,shiftCell,base,scheduleSize h]
      μ (time NL NR g p h J cut U D) (fun r ν =>
        r=(finish base NL NR g h J cut : ℤ) ∧
        Seg ν base (SourceControlLayout.values h J cut) ∧
        SourceBandPairData.Stored ν fL fR (sourceBase base) NL NR g p (modulus h J) shift ∧
        SourceBandBankData.Stored ν fL fR
          (LightSourceBandHost.bankHeader (sourceBase base) NL NR g h J) NL NR g h J cut
          (LightSourceBandHost.occurrenceBase (sourceBase base) NL NR g h J) (p : ℤ) shift ∧
        Kept μ ν base) := by
  have hsControl : LightSourceControls.space (sourceBase base) h J ≤ lim.space :=
    (le_max_left _ _).trans hspace
  have hsSource : LightSourceBandHost.space (sourceBase base) NL NR g p h J cut U D ≤ lim.space :=
    (le_max_right _ _).trans hspace
  have hwControl : (LightSourceControls.word h J cut : ℤ) ≤ lim.word :=
    (Int.ofNat_le.mpr (le_max_left _ _)).trans hword
  have hwSource : (LightSourceBandHost.word NL NR g p h J U D : ℤ) ≤ lim.word :=
    (Int.ofNat_le.mpr (le_max_right _ _)).trans hword
  have hbaseSource : base ≤ sourceBase base := Nat.le_add_right _ _
  have hbaseBound : sourceBase base ≤ lim.space := by unfold LightSourceControls.space at hsControl; omega
  have hsourceBound : base+3 ≤ lim.space := hbaseBound
  have hK : (downsetCap (J*(512*h)) cut : ℤ) ≤ lim.word := by
    apply (Int.ofNat_le.mpr (show downsetCap (J*(512*h)) cut ≤ LightSourceControls.word h J cut from ?_)).trans hwControl
    unfold LightSourceControls.word LightSourceControls.spanWord SourceControlLayout.word
    omega
  have hS : (LightBlockSourceCatalog.count h J : ℤ) ≤ lim.word := by
    apply (Int.ofNat_le.mpr (show LightBlockSourceCatalog.count h J ≤ LightSourceControls.word h J cut from ?_)).trans hwControl
    unfold LightSourceControls.word LightSourceControls.spanWord SourceControlLayout.word
    omega
  have hsEnd : finish base NL NR g h J cut ≤ lim.space := by
    have hsb := (le_max_right _ _).trans hsSource
    have hsd := (le_max_left _ _).trans hsb
    unfold LightOutputDecodeDigits.space at hsd
    unfold finish LightSourceBandHost.finish
    omega
  apply Meets.of_body C.main
  unfold body time
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.setToThen (sourceBase base : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, sourceBase, ]; first | omega | (ring_nf; omega)) | omega | (simp [sourceBase] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, sourceBase] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
  have hcontrolsCall := C.controls.meets (d := d+1) (μ := μ) (dst := base) (work := sourceBase base)
    hw (by omega) hcut le_rfl hsControl hwControl
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      first
        | refine Ends.callToThen (hcontrolsCall _ (by omega)) ?_ ?_ ?_ ?_
        | refine Ends.callToThen hcontrolsCall ?_ ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => omega
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
      on_goal -1 => (rintro rSpan ν₁ ⟨hrSpan,controlData,keptControl⟩; try with_unfolding_none refine Ends.skip ?_))
  have hreadK : ν₁ base=(downsetCap (J*(512*h)) cut : ℤ) := by
    simpa [SourceControlLayout.values] using controlData.getD (i := 0) (by simp [SourceControlLayout.values]) 0
  have hreadS : ν₁ (base+1)=(LightBlockSourceCatalog.count h J : ℤ) := by
    simpa [SourceControlLayout.values] using controlData.getD (i := 1) (by simp [SourceControlLayout.values]) 0
  have haddr : ((base : ℤ)+1).toNat=base+1 := by omega
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.setToThen (downsetCap (J*(512*h)) cut : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hreadK, sourceBase, ]; first | omega | (ring_nf; omega)) | omega | (simp [hreadK, sourceBase] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, hreadK, sourceBase] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.setToThen (LightBlockSourceCatalog.count h J : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hreadS, haddr, sourceBase, ]; first | omega | (ring_nf; omega)) | omega | (simp [hreadS, haddr, sourceBase] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, hreadS, haddr, sourceBase] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
  have cover₁ := hcover.of_kept keptControl hmaps hcandidates hleft hright
  have hsourceCall := C.source.meets (d := d+1) (μ := ν₁) (srcL := srcL) (headL := headL)
    (srcR := srcR) (headR := headR) (shiftCell := shiftCell) (base := sourceBase base)
    (NL := NL) (NR := NR) (g := g) (p := p) (h := h) (J := J) (cut := cut) (U := U) (D := D) (shift := shift)
    fL fR hw (by omega) hg hp hcut (hsrcL.trans hbaseSource) (hsrcR.trans hbaseSource)
    (hheadL.trans hbaseSource) (hheadR.trans hbaseSource) (hshiftCell.trans_le hbaseSource)
    (hmaps.trans hbaseSource) (hcandidates.trans hbaseSource) (hleft.trans hbaseSource) (hright.trans hbaseSource)
    hsSource hwSource hshift
    ((keptControl _ (by omega)).trans hlenL) ((keptControl _ (by omega)).trans hlenR)
    ((keptControl _ (by omega)).trans hcountL) ((keptControl _ (by omega)).trans hcountR)
    ((keptControl _ hshiftCell).trans hshiftRead)
    (fun j hj => (keptControl _ (by omega)).trans (hreadL j hj))
    (fun j hj => (keptControl _ (by omega)).trans (hreadR j hj)) hvaluesL hvaluesR cover₁
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      first
        | refine Ends.callToThen (hsourceCall _ (by omega)) ?_ ?_ ?_ ?_
        | refine Ends.callToThen hsourceCall ?_ ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hrSpan, ]; first | omega | (ring_nf; omega)) | omega | (simp [hrSpan] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => omega
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, hrSpan] <;> omega)
      on_goal -1 => (rintro rSource ν₂ ⟨hrSource,pairData,bankData,keptSource⟩; try with_unfolding_none refine Ends.skip ?_))
  have hrSource' : rSource=(finish base NL NR g h J cut : ℤ) := hrSource
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.setToThen (finish base NL NR g h J cut : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hrSource', ]; first | omega | (ring_nf; omega)) | omega | (simp [hrSource'] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, hrSource'] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
  refine ⟨rfl,?_,pairData,bankData,?_⟩
  · intro i hi
    have hi' : i < 3 := by simpa [SourceControlLayout.values] using hi
    exact (keptSource _ (by unfold sourceBase; omega)).trans (controlData i hi)
  · intro a ha
    exact (keptSource _ (ha.trans_le hbaseSource)).trans (keptControl a ha)

end ThreeSum.LightSourceControlsHost
end

section
/-! unit: Submission.ThreeSum.LightSourceControlsHostProgram (from Submission/Submission/ThreeSum/LightSourceControlsHostProgram.lean) -/

/-! # Closed original source program with computed bank dimensions -/

namespace ThreeSum.LightSourceControlsHostProgram

open Light

def program : Program := LightSourceBandHostProgram.program ++
  [LightDownsetSize.body 66 73,LightSubsetSetup.body 67 71 72,
    LightPascal.buildBody 68 69,fillBody,LightPascal.rowBody 70,LightArray.linearBody,
    powTableBody,LightSubsetAddress.rankBody 72,LightSubsetOffset.body,
    LightNatPower.body,log2Body,LightSourceControlsMax.body,
    LightSourceControlsSpan.body 76,LightSourceControls.body 74 65 75 77,
    LightSourceControlsHost.body 78 64]

def retainedProcs : LightBlockSourceRetainedHost.Procs program 0 :=
  ⟨1,2,3,4,5,22,rfl,rfl,rfl,rfl,
    ⟨6,12,⟨7,8,9,10,11,rfl,rfl,rfl,rfl,rfl,rfl⟩,
      ⟨13,⟨14,15,16,17,rfl,rfl,rfl,⟨18,19,20,21,rfl,rfl,rfl,rfl,rfl⟩,rfl⟩,rfl⟩,rfl⟩,
    ⟨23,24,25,rfl,rfl,
      ⟨26,27,28,40,29,30,31,32,33,34,35,36,37,38,39,
        rfl,rfl,rfl,rfl,rfl,rfl,rfl,⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,rfl,rfl⟩,rfl⟩,rfl⟩

def batchProcs : LightBlockSourceBatch.Procs program 42 := ⟨41,⟨0,retainedProcs,rfl⟩,rfl⟩

def banksProcs : LightSourceBandBanks.Procs program 49 :=
  ⟨46,47,48,45,rfl,rfl,rfl,⟨44,⟨43,42,rfl,batchProcs,rfl⟩,rfl⟩,rfl⟩

def originalProcs : LightSourceBucketOriginal.Procs program 50 :=
  ⟨51,56,⟨52,53,54,55,rfl,rfl,rfl,rfl,rfl⟩,⟨57,58,rfl,rfl,rfl⟩,rfl⟩

def setupProcs : LightSourceBandSetup.Procs program 62 :=
  ⟨61,60,rfl,⟨59,⟨50,originalProcs,rfl⟩,rfl⟩,rfl⟩

def pairProcs : LightSourceBandPair.Procs program 63 := ⟨62,55,setupProcs,rfl,rfl⟩

def sourceProcs : LightSourceBandHost.Procs program 64 := ⟨63,49,pairProcs,banksProcs,rfl⟩

def controlProcs : LightSourceControls.Procs program 78 :=
  ⟨74,65,75,77,76,66,67,68,69,70,71,72,73,rfl,rfl,
    ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,rfl,rfl,rfl,rfl,rfl⟩

def programProcs : LightSourceControlsHost.Procs program 79 := ⟨78,64,controlProcs,sourceProcs,rfl⟩

theorem program_length : program.length=80 := rfl

end ThreeSum.LightSourceControlsHostProgram
end

section
/-! unit: Submission.ThreeSum.SourceFiniteData (from Submission/Submission/ThreeSum/SourceFiniteData.lean) -/

/-! # Retained source banks for the concrete normalized finite arrays -/

namespace ThreeSum.SourceFiniteData

open Light GlobalEncoding OutputDecodeRecords BandPartition BandCandidateRows BandRawA

structure Stored (μ : ℕ → ℤ) (base g p h J cut : ℕ) (B C : List ℤ) (shift r : ℤ) : Prop where
  returned : r=(LightSourceControlsHost.finish base B.length C.length g h J cut : ℤ)
  controls : Seg μ base (SourceControlLayout.values h J cut)
  buckets : SourceBandPairData.Stored μ (fun j => B.getD j 0) (fun j => C.getD j 0)
    (LightSourceControlsHost.sourceBase base) B.length C.length g p (BlockSourceEncoding.modulus h J) shift
  banks : SourceBandBankData.Stored μ (fun j => B.getD j 0) (fun j => C.getD j 0)
    (LightSourceBandHost.bankHeader (LightSourceControlsHost.sourceBase base) B.length C.length g h J)
    B.length C.length g h J cut
    (LightSourceBandHost.occurrenceBase (LightSourceControlsHost.sourceBase base) B.length C.length g h J)
    (p : ℤ) shift

theorem Stored.occurrence {μ : ℕ → ℤ} {base g p h J cut i k : ℕ} {B C : List ℤ} {shift r : ℤ}
    (H : Stored μ base g p h J cut B C shift r)
    (hi : i < SourceBandPairSlices.count B.length C.length g) (hk : k < LightBlockSourceCatalog.count h J) :
    LightBlockSourceBatch.BankAt μ
      (SourceBandBankLayout.baseAt
        (LightSourceBandHost.bankHeader (LightSourceControlsHost.sourceBase base) B.length C.length g h J+5)
        h J cut i) (LightBlockSourceCatalog.count h J) cut k (p : ℤ) shift
      (finiteBandPositions B.length g i) (fun t : Fin B.length => B.getD t.val 0)
      (finiteBandPositions C.length g i) (fun t : Fin C.length => C.getD t.val 0)
      (BlockSourceOccurrenceOrder.representative h J k) :=
  SourceBandFinite.occurrence H.banks hi hk

theorem Stored.decoded {μ : ℕ → ℤ} {base g p h J cut i k : ℕ} {B C : List ℤ} {shift r : ℤ}
    (H : Stored μ base g p h J cut B C shift r)
    (hi : i < SourceBandPairSlices.count B.length C.length g) (hk : k < localCount h^J) :
    LightBlockSourceBatch.BankAt μ
      (SourceBandBankLayout.baseAt
        (LightSourceBandHost.bankHeader (LightSourceControlsHost.sourceBase base) B.length C.length g h J+5)
        h J cut i) (LightBlockSourceCatalog.count h J) cut
      (OutputDecodeOccurrenceCode.code (scheduleSize h) (layerCount h) J k) (p : ℤ) shift
      (finiteBandPositions B.length g i) (fun t : Fin B.length => B.getD t.val 0)
      (finiteBandPositions C.length g i) (fun t : Fin C.length => C.getD t.val 0)
      ((GlobalKeyEnumeration.globalRecords h J).getD k (outputDefault h J)) :=
  SourceBandFinite.decoded H.banks hi hk

/-- The actual color/band payload with its normalized lists exposed, so
the owner records and finite source banks use the very same B/C witnesses. -/
def Normalized (μ : ℕ → ℤ) (av ae bv be cv ce tables rec vals g : ℕ) (hg : 0 < g)
    (originalA originalB originalC A B C : List ℤ)
    (hsA : A.Pairwise (· < ·)) (hsB : B.Pairwise (· < ·)) (hsC : C.Pairwise (· < ·)) (r : ℤ) : Prop :=
  let rs := sortedRecords A B C g hg hsA hsB hsC
  r=((items A.length g rs).length : ℤ) ∧
    LightBandPreprocessing.Represents μ av ae g hg originalA A hsA ∧
    LightBandPreprocessing.Represents μ bv be g hg originalB B hsB ∧
    LightBandPreprocessing.Represents μ cv ce g hg originalC C hsC ∧
    LightBandEnumeration.Tables μ tables
      (family (fun i => A.getD i 0) A.length g hg (LightSortedBands.getD_strict hsA))
      (family (fun i => B.getD i 0) B.length g hg (LightSortedBands.getD_strict hsB))
      (family (fun i => C.getD i 0) C.length g hg (LightSortedBands.getD_strict hsC)) ∧
    Seg μ rec (cells rs) ∧
    BandRawA.Stored μ vals (LightBandRawA.ownerBase vals rs.length g)
      (LightBandRawA.positionBase vals rs.length g) (fun i => A.getD i 0) (items A.length g rs)

theorem Normalized.to_output {μ : ℕ → ℤ} {av ae bv be cv ce tables rec vals g : ℕ} {hg : 0 < g}
    {originalA originalB originalC A B C : List ℤ}
    {hsA : A.Pairwise (· < ·)} {hsB : B.Pairwise (· < ·)} {hsC : C.Pairwise (· < ·)} {r : ℤ}
    (H : Normalized μ av ae bv be cv ce tables rec vals g hg originalA originalB originalC A B C hsA hsB hsC r) :
    LightBandRawAColor.Output μ av ae bv be cv ce tables rec vals g hg originalA originalB originalC r :=
  ⟨A,hsA,B,hsB,C,hsC,H⟩

theorem Normalized.of_output {μ : ℕ → ℤ} {av ae bv be cv ce tables rec vals g : ℕ} {hg : 0 < g}
    {originalA originalB originalC : List ℤ} {r : ℤ}
    (H : LightBandRawAColor.Output μ av ae bv be cv ce tables rec vals g hg originalA originalB originalC r) :
    ∃ (A : List ℤ) (hsA : A.Pairwise (· < ·))
      (B : List ℤ) (hsB : B.Pairwise (· < ·)) (C : List ℤ) (hsC : C.Pairwise (· < ·)),
      Normalized μ av ae bv be cv ce tables rec vals g hg originalA originalB originalC A B C hsA hsB hsC r := H

end ThreeSum.SourceFiniteData
end

section
/-! unit: Submission.ThreeSum.SourceFiniteRetention (from Submission/Submission/ThreeSum/SourceFiniteRetention.lean) -/

/-! # Preservation of the original finite normalization and incidence data -/

namespace ThreeSum.SourceFiniteData

open Light BandPartition BandCandidateRows BandRawA

theorem Normalized.keep {μ ν : ℕ → ℤ} {av ae bv be cv ce tables rec vals g n bound : ℕ}
    {hg : 0 < g} {originalA originalB originalC A B C : List ℤ}
    {hsA : A.Pairwise (· < ·)} {hsB : B.Pairwise (· < ·)} {hsC : C.Pairwise (· < ·)} {r : ℤ}
    (H : Normalized μ av ae bv be cv ce tables rec vals g hg originalA originalB originalC A B C hsA hsB hsC r)
    (hk : Kept μ ν bound)
    (hA : originalA.length ≤ n) (hB : originalB.length ≤ n) (hC : originalC.length ≤ n)
    (hav : av+n ≤ bound) (hae : ae+2+2*n ≤ bound)
    (hbv : bv+n ≤ bound) (hbe : be+2+2*n ≤ bound)
    (hcv : cv+n ≤ bound) (hce : ce+2+2*n ≤ bound)
    (htables : tables+ColorBandBounds.count n g ≤ bound)
    (hrecords : rec+4*ColorBandBounds.count n g ≤ bound)
    (hcatalog : LightBandRawA.space vals (ColorBandBounds.count n g) g ≤ bound) :
    Normalized ν av ae bv be cv ce tables rec vals g hg originalA originalB originalC A B C hsA hsB hsC r := by
  obtain ⟨hr,repA,repB,repC,tablesAt,recordRows,incidences⟩ := H
  have hnA := repA.2.1.trans hA
  have hnB := repB.2.1.trans hB
  have hnC := repC.2.1.trans hC
  let FA := family (fun i => A.getD i 0) A.length g hg (LightSortedBands.getD_strict hsA)
  let FB := family (fun i => B.getD i 0) B.length g hg (LightSortedBands.getD_strict hsB)
  let FC := family (fun i => C.getD i 0) C.length g hg (LightSortedBands.getD_strict hsC)
  let rs := sortedRecords A B C g hg hsA hsB hsC
  have ha : FA.size ≤ size n g := size_mono hnA
  have hb : FB.size ≤ size n g := size_mono hnB
  have hc : FC.size ≤ size n g := size_mono hnC
  have hcount : LightBandEnumeration.count FA.size FB.size FC.size ≤ ColorBandBounds.count n g := by
    have hm := LightBandEnumeration.count_mono ha hb hc
    have he : LightBandEnumeration.count (size n g) (size n g) (size n g)=ColorBandBounds.count n g := by
      unfold LightBandEnumeration.count ColorBandBounds.count
      ring
    rwa [he] at hm
  have hlen : rs.length ≤ ColorBandBounds.count n g := by
    simpa only [rs,sortedRecords,records_length,FA,FB,FC] using hcount
  have hitems : (items A.length g rs).length ≤ g*rs.length := items_length_le ..
  have hgc := Nat.mul_le_mul_left g hlen
  have hfour := Nat.mul_le_mul_left 4 hlen
  dsimp only [rs] at hitems hgc
  refine ⟨hr,repA.keep hk (by omega) (by omega),repB.keep hk (by omega) (by omega),
    repC.keep hk (by omega) (by omega),?_,?_,?_⟩
  · exact LightBandRawAColor.tables_keep tablesAt hk ((Nat.add_le_add_left hcount tables).trans htables)
  · exact recordRows.of_kept hk (by simpa only [cells_length] using (show rec+4*rs.length ≤ bound by omega))
  · apply incidences.of_kept hk
    all_goals
      change _ ≤ bound
      simp only [LightBandRawA.space,LightBandRawA.positionBase,LightBandRawA.ownerBase,LightBandRawA.capacity] at hcatalog ⊢
      omega

end ThreeSum.SourceFiniteData
end

section
/-! unit: Submission.ThreeSum.LightBandPrimeStage (from Submission/Submission/ThreeSum/LightBandPrimeStage.lean) -/

/-!
# The executed common-prime stage at the actual integer schedule

This interface consumes the physical records produced by the band catalog.
It derives every flag, band-start and candidate-count premise from that
catalog, computes the depth and pool, and returns the arithmetic guard and
the finite physical-domain false-mass bound at the actual execution cost.
-/

namespace ThreeSum.LightBandPrimeStage

open Light BandEnumeration BandCandidateRows Scales BandScales CostLedger

set_option maxHeartbeats 1800000
set_option maxRecDepth 10000

def finiteMass (n q nA nB nC : ℕ) (A B C : ℕ → ℤ) (rs : List Record) : ℕ :=
  Arithmetic.weightedFalseCount (BandRawA.finiteAllProducts nA nB nC (bandSize n) rs)
    (fun t => C t.2.2.val-B t.2.1.val-BandRawA.valueAt nA (bandSize n) rs A t.1.val)
    (Auxiliary.moduli (WeightedScore.auxiliarySet (LightPrimePool.prime (primeWindow n))
      (LightPrimePool.size (primeWindow n)))) q

theorem finiteMass_eq_physical (n q nA nB nC : ℕ) (A B C : ℕ → ℤ) (rs : List Record) :
    finiteMass n q nA nB nC A B C rs=BandPrimeScales.physicalMass n q nA nB nC A B C rs := by
  rw [BandPrimeScales.physicalMass_eq_score]
  exact BandRawA.finiteAll_weightedFalseCount _ _ _ _ _ _ _ _ _ _ _

theorem records_valid {A B C : Family} {nA nB nC g : ℕ}
    (hA : A.size=BandPartition.size nA g)
    (hB : B.size=BandPartition.size nB g)
    (hC : C.size=BandPartition.size nC g) (hg : 0 < g) :
    ∀ r ∈ records A B C, r.flag=1 → r.a*g ≤ nA ∧ r.b*g ≤ nB ∧ r.c*g ≤ nC := by
  intro r hr hf
  obtain ⟨ha,hb,hc,_⟩ := records_sound hr hf
  rw [hA] at ha
  rw [hB] at hb
  rw [hC] at hc
  exact ⟨(BandPartition.start_lt hg ha).le,(BandPartition.start_lt hg hb).le,
    (BandPartition.start_lt hg hc).le⟩

theorem records_count_bound {A B C : Family} {n nA nB nC : ℕ}
    (hA : A.size=BandPartition.size nA (bandSize n))
    (hB : B.size=BandPartition.size nB (bandSize n))
    (hC : C.size=BandPartition.size nC (bandSize n))
    (ha : nA ≤ n) (hb : nB ≤ n) (hc : nC ≤ n) :
    (records A B C).length ≤ 3*bandCount n^2 :=
  count_bound (hA.le.trans (SourceBandCosts.size_le_bandCount ha))
    (hB.le.trans (SourceBandCosts.size_le_bandCount hb))
    (hC.le.trans (SourceBandCosts.size_le_bandCount hc))

abbrev program := LightBandPrimeSetup.program

variable {lim : Limits} {d : ℕ} {μ : ℕ → ℤ}
    {a b c n nA nB nC k recs free : ℕ}

theorem program_meets (A B C : Family)
    (hA : A.size=BandPartition.size nA (bandSize n))
    (hB : B.size=BandPartition.size nB (bandSize n))
    (hC : C.size=BandPartition.size nC (bandSize n))
    (hn : 0 < n) (hnA : nA ≤ n) (hnB : nB ≤ n) (hnC : nC ≤ n)
    (hR : 4 ≤ radix n)
    (hbudget : divisorBudget k n*primeWindow n ≤ candidateCount n*(4*(k+2)*(inputBits n+1)))
    (hw : (lim.space : ℤ) ≤ lim.word)
    (ha : a+nA ≤ free) (hb : b+nB ≤ free) (hc : c+nC ≤ free)
    (hrecs : recs+4*(records A B C).length ≤ free)
    (hspace : LightBandPrimeSetup.space free (ArithmeticStageBounds.maxMod n) (bandSize n)
      (radix n) (primeWindow n) (n^k) ≤ lim.space)
    (hword : (LightBandPrimeSetup.word (ArithmeticStageBounds.maxMod n) nA nB nC (bandSize n)
      (records A B C).length (radix n) (primeWindow n) (n^k) : ℤ) ≤ lim.word)
    (hd : d+Nat.clog 2 (ArithmeticStageBounds.maxMod n)+10 ≤ lim.depth)
    (hrecords : Seg μ recs (cells (records A B C)))
    (hvaluesA : ∀ i < nA, |μ (a+i)| ≤ (n^k : ℤ))
    (hvaluesB : ∀ i < nB, |μ (b+i)| ≤ (n^k : ℤ))
    (hvaluesC : ∀ i < nC, |μ (c+i)| ≤ (n^k : ℤ)) :
    Meets lim program 24 d
      [a,b,c,nA,nB,nC,bandSize n,recs,(records A B C).length,radix n,primeWindow n,free] μ
      (BandPrimeCosts.timeBudget k n)
      (fun result ν =>
        result=(BandPrimeScales.modulus n nA nB nC
          (fun i => μ (a+i)) (fun i => μ (b+i)) (fun i => μ (c+i)) (records A B C) : ℤ) ∧
        0 < result ∧ 4*result ≤ (radix n : ℤ) ∧
        SegN ν free (LightPrimePool.values (primeWindow n)) ∧
        (∀ i ≤ primeDepth radix n, ν (free+3*primeWindow n+i)=
          (LightBandPrimeConstruction.modulus (primeWindow n) nA nB nC (bandSize n)
            (fun j => μ (a+j)) (fun j => μ (b+j)) (fun j => μ (c+j)) (records A B C) i : ℤ)) ∧
        (finiteMass n result.toNat nA nB nC
          (fun i => μ (a+i)) (fun i => μ (b+i)) (fun i => μ (c+i)) (records A B C) : ℝ) ≤
            MassScales.falseMajorant k n ∧ Kept μ ν free) := by
  have hcount := records_count_bound hA hB hC hnA hnB hnC
  have hy : 0 < primeWindow n := by have := primeWindow_ge_two n; omega
  have hp := LightBandPrimeSetup.program_meets (d := d) (μ := μ) (a := a) (b := b) (c := c)
    (records A B C) hw hy (bandSize_pos n) ha hb hc hrecs hspace hword hd hrecords
    (fun _ hr => records_flag hr) (records_valid hA hB hC (bandSize_pos n))
    (by simpa only [Nat.cast_pow] using hvaluesA)
    (by simpa only [Nat.cast_pow] using hvaluesB)
    (by simpa only [Nat.cast_pow] using hvaluesC)
    (BandPrimeScales.resource_modulus_bound hR)
  refine hp.mono (BandPrimeCosts.setup_time_le_budget k hn hcount) ?_
  rintro result ν ⟨hresult,hpool,hprefix,hkeep⟩
  have hres : result=(BandPrimeScales.modulus n nA nB nC
      (fun i => μ (a+i)) (fun i => μ (b+i)) (fun i => μ (c+i)) (records A B C) : ℤ) := hresult
  have hpos := BandPrimeChoice.modulus_pos (nA := nA) (nB := nB) (nC := nC) (g := bandSize n)
    (LightPrimePool.prime (primeWindow n))
    (fun i => μ (a+i)) (fun i => μ (b+i)) (fun i => μ (c+i)) (records A B C)
    (LightPrimePool.size_pos hy) (fun _ hi => (LightPrimePool.prime_spec hi).1) (primeDepth radix n)
  have hguard := BandPrimeScales.modulus_guard (nA := nA) (nB := nB) (nC := nC)
    (fun i => μ (a+i)) (fun i => μ (b+i)) (fun i => μ (c+i)) (records A B C) hR
  refine ⟨hres,?_,?_,hpool,hprefix,?_,hkeep⟩
  · rw [hres]
    exact_mod_cast hpos
  · rw [hres]
    exact_mod_cast hguard
  · rw [hres,Int.toNat_natCast,finiteMass_eq_physical]
    exact BandPrimeScales.physical_false_mass_le
      (fun i => μ (a+i)) (fun i => μ (b+i)) (fun i => μ (c+i)) (records A B C)
      hcount hbudget hvaluesA hvaluesB hvaluesC

end ThreeSum.LightBandPrimeStage
end

section
/-! unit: Submission.ThreeSum.LightEncodedColorPrime (from Submission/Submission/ThreeSum/LightEncodedColorPrime.lean) -/

/-! # Read the actual normalized band headers and construct one common prime -/

namespace ThreeSum.LightEncodedColorPrime

open Light BandPartition BandCandidateRows BandRawA SourceFiniteInputs

set_option maxHeartbeats 2200000
set_option maxRecDepth 12000

def count (nA nB nC g : ℕ) : ℕ :=
  size nB g*size nC g+size nA g*size nB g+size nA g*size nC g

def moduli (A B C : List ℤ) (g : ℕ) (hg : 0 < g)
    (hsA : A.Pairwise (· < ·)) (hsB : B.Pairwise (· < ·)) (hsC : C.Pairwise (· < ·)) (y : ℕ) : ℕ → ℕ :=
  LightBandPrimeConstruction.modulus y A.length B.length C.length g
    (fun j => A.getD j 0) (fun j => B.getD j 0) (fun j => C.getD j 0)
    (sortedRecords A B C g hg hsA hsB hsC)

def body (pCore : ℕ) : Stmt :=
  (Stmt.seq (
  .set 11 (M (v 1)) ) (Stmt.seq (
  .set 12 (M (v 3)) ) (Stmt.seq (
  .set 13 (M (v 5)) ) (Stmt.seq (
  .set 14 (M ((Expr.op Op.add (v 1 ) ( k 1)))) ) (Stmt.seq (
  .set 15 (M ((Expr.op Op.add (v 3 ) ( k 1)))) ) (Stmt.seq (
  .set 16 (M ((Expr.op Op.add (v 5 ) ( k 1)))) ) (Stmt.seq (
  .set 17 ((Expr.op Op.add (Expr.op Op.add ((Expr.op Op.mul (v 15 ) ( v 16)) ) ( (Expr.op Op.mul (v 14 ) ( v 15)) )) ( (Expr.op Op.mul (v 14 ) ( v 16))))) ) (
  .call pCore [v 0,v 2,v 4,v 11,v 12,v 13,v 6,v 7,v 17,v 8,v 9,v 10] 0
))))))))

def program : Program := LightEncodedColorPrimeCore.program ++ [body 23]

theorem program_length : program.length=25 := rfl

def time (maxMod nA nB nC g M y U : ℕ) : ℕ :=
  LightEncodedColorPrimeCore.time maxMod g (count nA nB nC g) M y U+400

def word (maxMod nA nB nC g M y U : ℕ) : ℕ :=
  LightEncodedColorPrimeCore.word maxMod nA nB nC g (count nA nB nC g) M y U+
    nA+nB+nC+count nA nB nC g+100

variable {lim : Limits} {d : ℕ} {μ : ℕ → ℤ}

theorem program_meets {av ae bv be cv ce tables rec vals g M y free maxMod U : ℕ} {hg : 0 < g}
    {originalA originalB originalC A B C : List ℤ}
    {hsA : A.Pairwise (· < ·)} {hsB : B.Pairwise (· < ·)} {hsC : C.Pairwise (· < ·)} {rA : ℤ}
    (hw : (lim.space : ℤ) ≤ lim.word) (hy : 0 < y)
    (hav : av+A.length ≤ free) (hbv : bv+B.length ≤ free) (hcv : cv+C.length ≤ free)
    (hae : ae+2 ≤ free) (hbe : be+2 ≤ free) (hce : ce+2 ≤ free)
    (hrec : rec+4*count A.length B.length C.length g ≤ free)
    (hspace : LightEncodedColorPrimeCore.space free maxMod g M y U ≤ lim.space)
    (hword : (word maxMod A.length B.length C.length g M y U : ℤ) ≤ lim.word)
    (hd : d+Nat.clog 2 maxMod+10 ≤ lim.depth)
    (hA : ∀ z ∈ originalA, |z| ≤ (U : ℤ))
    (hB : ∀ z ∈ originalB, |z| ≤ (U : ℤ))
    (hC : ∀ z ∈ originalC, |z| ≤ (U : ℤ))
    (H : SourceFiniteData.Normalized μ av ae bv be cv ce tables rec vals g hg
      originalA originalB originalC A B C hsA hsB hsC rA)
    (hmax : (4*y)^(LightBandPrimeDepth.depth M y+1) ≤ maxMod) :
    Meets lim program 24 d [av,ae,bv,be,cv,ce,g,rec,M,y,free] μ
      (time maxMod A.length B.length C.length g M y U)
      (fun result ν =>
        result=(moduli A B C g hg hsA hsB hsC y (LightBandPrimeDepth.depth M y) : ℤ) ∧
        EncodedColorPrimeData.Stored ν free M y (moduli A B C g hg hsA hsB hsC y) ∧ Kept μ ν free) := by
  obtain ⟨_,repA,repB,repC,_,recordRows,_⟩ := H
  obtain ⟨hlenA,hcountA⟩ := prepared_headers repA
  obtain ⟨hlenB,hcountB⟩ := prepared_headers repB
  obtain ⟨hlenC,hcountC⟩ := prepared_headers repC
  let rs := sortedRecords A B C g hg hsA hsB hsC
  have hrs : rs.length=count A.length B.length C.length g := by
    simp only [rs,sortedRecords,records_length]
    rfl
  have hsrcA := prepared_read repA
  have hsrcB := prepared_read repB
  have hsrcC := prepared_read repC
  have hbA := prepared_bound repA hA
  have hbB := prepared_bound repB hB
  have hbC := prepared_bound repC hC
  have hcoreWord : (LightEncodedColorPrimeCore.word maxMod A.length B.length C.length g
      (count A.length B.length C.length g) M y U : ℤ) ≤ lim.word :=
    (Int.ofNat_le.mpr (show LightEncodedColorPrimeCore.word maxMod A.length B.length C.length g
      (count A.length B.length C.length g) M y U ≤ word maxMod A.length B.length C.length g M y U by unfold word; omega)).trans hword
  have hall (z : ℕ) (hz : z ≤ word maxMod A.length B.length C.length g M y U) : (z : ℤ) ≤ lim.word :=
    (Int.ofNat_le.mpr hz).trans hword
  have hnA := hall A.length (by unfold word; omega)
  have hnB := hall B.length (by unfold word; omega)
  have hnC := hall C.length (by unfold word; omega)
  have hGA := size_le A.length g
  have hGB := size_le B.length g
  have hGC := size_le C.length g
  have hcount := hall (count A.length B.length C.length g) (by unfold word; omega)
  have hcountZ : (size B.length g : ℤ)*(size C.length g : ℤ)+
      (size A.length g : ℤ)*(size B.length g : ℤ)+(size A.length g : ℤ)*(size C.length g : ℤ) ≤ lim.word := by
    simpa only [count,Nat.cast_add,Nat.cast_mul] using hcount
  have hBC0 : (0 : ℤ) ≤ (size B.length g : ℤ)*(size C.length g : ℤ) := by positivity
  have hAB0 : (0 : ℤ) ≤ (size A.length g : ℤ)*(size B.length g : ℤ) := by positivity
  have hAC0 : (0 : ℤ) ≤ (size A.length g : ℤ)*(size C.length g : ℤ) := by positivity
  have hfree : free+6 ≤ lim.space := by
    have hh := (le_max_left _ _).trans hspace
    unfold LightPrimePool.space EncodedColorPrimeData.poolBase at hh
    omega
  have haa : ((ae : ℤ)+1).toNat=ae+1 := by omega
  have hba : ((be : ℤ)+1).toNat=be+1 := by omega
  have hca : ((ce : ℤ)+1).toNat=ce+1 := by omega
  apply Meets.of_body (p := 24) (by rfl : program[24]?=some (body 23))
  unfold body time
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.setToThen (A.length : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hlenA, ]; first | omega | (ring_nf; omega)) | omega | (simp [hlenA] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, hlenA] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.setToThen (B.length : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hlenB, ]; first | omega | (ring_nf; omega)) | omega | (simp [hlenB] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, hlenB] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.setToThen (C.length : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hlenC, ]; first | omega | (ring_nf; omega)) | omega | (simp [hlenC] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, hlenC] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.setToThen (size A.length g : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hcountA, haa, ]; first | omega | (ring_nf; omega)) | omega | (simp [hcountA, haa] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, hcountA, haa] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.setToThen (size B.length g : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hcountB, hba, ]; first | omega | (ring_nf; omega)) | omega | (simp [hcountB, hba] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, hcountB, hba] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.setToThen (size C.length g : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hcountC, hca, ]; first | omega | (ring_nf; omega)) | omega | (simp [hcountC, hca] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, hcountC, hca] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.setToThen (count A.length B.length C.length g : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, count, ]; first | omega | (ring_nf; omega)) | omega | (simp [count] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, count] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
  have hflags : ∀ r ∈ rs, r.flag=0 ∨ r.flag=1 := fun _ hr => records_flag hr
  have hvalid : ∀ r ∈ rs, r.flag=1 → r.a*g ≤ A.length ∧ r.b*g ≤ B.length ∧ r.c*g ≤ C.length :=
    LightBandPrimeStage.records_valid rfl rfl rfl hg
  have hCore := (LightEncodedColorPrimeCore.program_meets (d := d+1) (μ := μ)
    (a := av) (b := bv) (c := cv) (nA := A.length) (nB := B.length) (nC := C.length)
    (g := g) (recs := rec) (M := M) (y := y) (free := free) (maxMod := maxMod) (U := U)
    rs hw hy hg hav hbv hcv (by simpa only [hrs] using hrec) hspace
    (by simpa only [hrs] using hcoreWord) (by omega) recordRows hflags hvalid
    (fun i hi => by rw [hsrcA i hi]; exact hbA i hi)
    (fun i hi => by rw [hsrcB i hi]; exact hbB i hi)
    (fun i hi => by rw [hsrcC i hi]; exact hbC i hi) hmax).append [body 23]
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      first
        | refine Ends.callToThen (hCore _ (by omega)) ?_ ?_ ?_ ?_
        | refine Ends.callToThen hCore ?_ ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hrs, ]; first | omega | (ring_nf; omega)) | omega | (simp [hrs] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => omega
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, hrs] <;> omega)
      on_goal -1 => (rintro result ν ⟨hresult,hdata,hkeep⟩; try with_unfolding_none refine Ends.skip ?_))
  have hmod : LightBandPrimeConstruction.modulus y A.length B.length C.length g
      (fun j => μ (av+j)) (fun j => μ (bv+j)) (fun j => μ (cv+j)) rs=
      moduli A B C g hg hsA hsB hsC y := by
    funext i
    exact BandPrimeChoice.modulus_congr rs hsrcA hsrcB hsrcC i
  rw [hmod] at hresult hdata
  exact ⟨hresult,hdata,hkeep⟩

end ThreeSum.LightEncodedColorPrime
end

section
/-! unit: Submission.ThreeSum.EncodedColorPrimeCosts (from Submission/Submission/ThreeSum/EncodedColorPrimeCosts.lean) -/

/-! # Actual finite budgets of the retained common-prime stage -/

namespace ThreeSum.EncodedColorPrimeCosts

open Light Scales BandScales CostLedger ArithmeticStageBounds

theorem core_time_eq (maxMod g R M y U : ℕ) :
    LightEncodedColorPrimeCore.time maxMod g R M y U=
      LightBandPrimeSetup.time maxMod g R M y U+760 := by
  unfold LightEncodedColorPrimeCore.time LightBandPrimeSetup.time LightBandPrimeConstruction.time
  omega

theorem time_eq (maxMod nA nB nC g M y U : ℕ) :
    LightEncodedColorPrime.time maxMod nA nB nC g M y U=
      LightBandPrimeSetup.time maxMod g (LightEncodedColorPrime.count nA nB nC g) M y U+1160 := by
  rw [LightEncodedColorPrime.time,core_time_eq]

theorem space_eq (free maxMod g M y U : ℕ) :
    LightEncodedColorPrimeCore.space free maxMod g M y U=
      LightBandPrimeSetup.space (EncodedColorPrimeData.poolBase free) maxMod g M y U := rfl

theorem count_mono {nA nB nC nA' nB' nC' g : ℕ} (ha : nA ≤ nA') (hb : nB ≤ nB') (hc : nC ≤ nC') :
    LightEncodedColorPrime.count nA nB nC g ≤ LightEncodedColorPrime.count nA' nB' nC' g := by
  have a := BandPartition.size_mono (g := g) ha
  have b := BandPartition.size_mono (g := g) hb
  have c := BandPartition.size_mono (g := g) hc
  unfold LightEncodedColorPrime.count
  exact Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul b c) (Nat.mul_le_mul a b)) (Nat.mul_le_mul a c)

theorem word_mono {maxMod nA nB nC nA' nB' nC' g M y U : ℕ}
    (ha : nA ≤ nA') (hb : nB ≤ nB') (hc : nC ≤ nC') :
    LightEncodedColorPrime.word maxMod nA nB nC g M y U ≤
      LightEncodedColorPrime.word maxMod nA' nB' nC' g M y U := by
  have hR := count_mono (g := g) ha hb hc
  have hmul := Nat.mul_le_mul_right (LightPrimePool.size y*g^3) hR
  unfold LightEncodedColorPrime.word LightEncodedColorPrimeCore.word
    LightBandWeightedScore.word LightBandWeightedScoreCell.word
  omega

theorem count_le {nA nB nC n : ℕ} (ha : nA ≤ n) (hb : nB ≤ n) (hc : nC ≤ n) :
    LightEncodedColorPrime.count nA nB nC (bandSize n) ≤ 3*bandCount n^2 := by
  have a := SourceBandCosts.size_le_bandCount ha
  have b := SourceBandCosts.size_le_bandCount hb
  have c := SourceBandCosts.size_le_bandCount hc
  have ab := Nat.mul_le_mul a b
  have ac := Nat.mul_le_mul a c
  have bc := Nat.mul_le_mul b c
  unfold LightEncodedColorPrime.count
  nlinarith

theorem time_le_budget {nA nB nC n : ℕ} (k : ℕ) (hn : 0 < n)
    (ha : nA ≤ n) (hb : nB ≤ n) (hc : nC ≤ n) :
    LightEncodedColorPrime.time (maxMod n) nA nB nC (bandSize n) (radix n) (primeWindow n) (n^k) ≤
      BandPrimeCosts.timeBudget k n+1160 := by
  rw [time_eq]
  exact Nat.add_le_add_right (BandPrimeCosts.setup_time_le_budget k hn (count_le ha hb hc)) 1160

theorem time_mono {maxMod nA nB nC nA' nB' nC' g M y U : ℕ}
    (ha : nA ≤ nA') (hb : nB ≤ nB') (hc : nC ≤ nC') :
    LightEncodedColorPrime.time maxMod nA nB nC g M y U ≤
      LightEncodedColorPrime.time maxMod nA' nB' nC' g M y U := by
  have hR := count_mono (g := g) ha hb hc
  unfold LightEncodedColorPrime.time LightEncodedColorPrimeCore.time LightBandPrimeChain.time
    LightBandPrimeMinimum.time LightBandWeightedScore.time
  gcongr

theorem moduli_pos {A B C : List ℤ} {g y : ℕ} {hg : 0 < g}
    {hsA : A.Pairwise (· < ·)} {hsB : B.Pairwise (· < ·)} {hsC : C.Pairwise (· < ·)}
    (hy : 0 < y) (i : ℕ) : 0 < LightEncodedColorPrime.moduli A B C g hg hsA hsB hsC y i :=
  BandPrimeChoice.modulus_pos (LightPrimePool.prime y)
    (fun j => A.getD j 0) (fun j => B.getD j 0) (fun j => C.getD j 0)
    (BandRawA.sortedRecords A B C g hg hsA hsB hsC) (LightPrimePool.size_pos hy)
    (fun j hj => (LightPrimePool.prime_spec hj).1) i

theorem scheduled_modulus_eq (n : ℕ) (A B C : List ℤ)
    (hsA : A.Pairwise (· < ·)) (hsB : B.Pairwise (· < ·)) (hsC : C.Pairwise (· < ·)) :
    LightEncodedColorPrime.moduli A B C (bandSize n) (bandSize_pos n) hsA hsB hsC (primeWindow n)
      (LightBandPrimeDepth.depth (radix n) (primeWindow n))=
      BandPrimeScales.modulus n A.length B.length C.length
        (fun j => A.getD j 0) (fun j => B.getD j 0) (fun j => C.getD j 0)
        (BandRawA.sortedRecords A B C (bandSize n) (bandSize_pos n) hsA hsB hsC) := rfl

theorem scheduled_modulus_guard {n : ℕ} {A B C : List ℤ}
    {hsA : A.Pairwise (· < ·)} {hsB : B.Pairwise (· < ·)} {hsC : C.Pairwise (· < ·)}
    (hR : 4 ≤ radix n) :
    4*LightEncodedColorPrime.moduli A B C (bandSize n) (bandSize_pos n) hsA hsB hsC (primeWindow n)
      (LightBandPrimeDepth.depth (radix n) (primeWindow n)) ≤ radix n := by
  rw [scheduled_modulus_eq]
  exact BandPrimeScales.modulus_guard _ _ _ _ hR

end ThreeSum.EncodedColorPrimeCosts
end

section
/-! unit: Submission.ThreeSum.EncodedColorNormalizedData (from Submission/Submission/ThreeSum/EncodedColorNormalizedData.lean) -/

/-! # Retained normalized pointers and the actual incidence-count cell -/

namespace ThreeSum.EncodedColorNormalizedData

open Light Scales BandScales ColorClassLists BandRawA EncodedColorLayout

def incidences (n : ℕ) (A B C : List ℤ) (hsA : A.Pairwise (· < ·))
    (hsB : B.Pairwise (· < ·)) (hsC : C.Pairwise (· < ·)) : List ℤ :=
  values (fun j => A.getD j 0)
    (items A.length (bandSize n) (sortedRecords A B C (bandSize n) (bandSize_pos n) hsA hsB hsC))

def Output (μ : ℕ → ℤ) (free n : ℕ) (color : Coloring.Parameter (inputBits n+1)) (x : Fin n → ℤ) : Prop :=
  Seg μ free (normalizedHeads free n (bandSize n)) ∧
  ∃ (A : List ℤ) (hsA : A.Pairwise (· < ·)) (B : List ℤ) (hsB : B.Pairwise (· < ·))
    (C : List ℤ) (hsC : C.Pairwise (· < ·)),
    μ (normalizedEnd free n (bandSize n))=((incidences n A B C hsA hsB hsC).length : ℤ) ∧
    SourceFiniteData.Normalized μ (av free n) (ae free n) (bv free n) (be free n) (cv free n) (ce free n)
      (tables free n) (rec free n (bandSize n)) (vals free n (bandSize n)) (bandSize n) (bandSize_pos n)
      (classList color x 0 1) (classList color x 1 1) (classList color x 2 (-1))
      A B C hsA hsB hsC ((incidences n A B C hsA hsB hsC).length : ℤ)

theorem records_length_le {A B C : List ℤ} {g n : ℕ} {hg : 0 < g}
    {hsA : A.Pairwise (· < ·)} {hsB : B.Pairwise (· < ·)} {hsC : C.Pairwise (· < ·)}
    (ha : A.length ≤ n) (hb : B.length ≤ n) (hc : C.length ≤ n) :
    (sortedRecords A B C g hg hsA hsB hsC).length ≤ ColorBandBounds.count n g := by
  have h := EncodedColorPrimeCosts.count_mono (g := g) ha hb hc
  have hright : LightEncodedColorPrime.count n n n g=ColorBandBounds.count n g := by
    unfold LightEncodedColorPrime.count ColorBandBounds.count
    ring
  rw [hright] at h
  simp only [sortedRecords, BandCandidateRows.records_length]
  exact h

theorem incidences_length_le {A B C : List ℤ} {n : ℕ}
    {hsA : A.Pairwise (· < ·)} {hsB : B.Pairwise (· < ·)} {hsC : C.Pairwise (· < ·)}
    (ha : A.length ≤ n) (hb : B.length ≤ n) (hc : C.length ≤ n) :
    (incidences n A B C hsA hsB hsC).length ≤ bandSize n*ColorBandBounds.count n (bandSize n) := by
  unfold incidences
  rw [values_length]
  exact (items_length_le ..).trans (Nat.mul_le_mul_left _ (records_length_le ha hb hc))

theorem incidences_bounded {A B C : List ℤ} {n U : ℕ}
    {hsA : A.Pairwise (· < ·)} {hsB : B.Pairwise (· < ·)} {hsC : C.Pairwise (· < ·)}
    (hA : ∀ j < A.length, |A.getD j 0| ≤ (U : ℤ)) :
    ∀ z ∈ incidences n A B C hsA hsB hsC, |z| ≤ (U : ℤ) := values_bounded hA

theorem heads_read {μ : ℕ → ℤ} {free n g : ℕ} (H : Seg μ free (normalizedHeads free n g)) :
    μ free=(av free n : ℤ) ∧ μ (free+1)=(ae free n : ℤ) ∧
    μ (free+2)=(bv free n : ℤ) ∧ μ (free+3)=(be free n : ℤ) ∧
    μ (free+4)=(cv free n : ℤ) ∧ μ (free+5)=(ce free n : ℤ) ∧
    μ (free+6)=(rec free n g : ℤ) ∧ μ (free+7)=(vals free n g : ℤ) := by
  have h (i : ℕ) (hi : i < 8) := H.getD (i := i) (by simpa [normalizedHeads] using hi) 0
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩
  · simpa [normalizedHeads] using h 0 (by omega)
  · simpa [normalizedHeads] using h 1 (by omega)
  · simpa [normalizedHeads] using h 2 (by omega)
  · simpa [normalizedHeads] using h 3 (by omega)
  · simpa [normalizedHeads] using h 4 (by omega)
  · simpa [normalizedHeads] using h 5 (by omega)
  · simpa [normalizedHeads] using h 6 (by omega)
  · simpa [normalizedHeads] using h 7 (by omega)

end ThreeSum.EncodedColorNormalizedData
end

section
/-! unit: Submission.ThreeSum.EncodedColorPrimeReadyData (from Submission/Submission/ThreeSum/EncodedColorPrimeReadyData.lean) -/

/-! # The same normalized finite witnesses and their actually selected prime -/

namespace ThreeSum.EncodedColorPrimeReadyData

open Light Scales BandScales ColorClassLists EncodedColorLayout EncodedColorNormalizedData

def moduli (n : ℕ) (A B C : List ℤ) (hsA : A.Pairwise (· < ·))
    (hsB : B.Pairwise (· < ·)) (hsC : C.Pairwise (· < ·)) : ℕ → ℕ :=
  LightEncodedColorPrime.moduli A B C (bandSize n) (bandSize_pos n) hsA hsB hsC (primeWindow n)

def selected (n : ℕ) (A B C : List ℤ) (hsA : A.Pairwise (· < ·))
    (hsB : B.Pairwise (· < ·)) (hsC : C.Pairwise (· < ·)) : ℕ :=
  moduli n A B C hsA hsB hsC (LightBandPrimeDepth.depth (radix n) (primeWindow n))

def Output (μ : ℕ → ℤ) (free n : ℕ) (color : Coloring.Parameter (inputBits n+1)) (x : Fin n → ℤ) : Prop :=
  Seg μ free (normalizedHeads free n (bandSize n)) ∧
  ∃ (A : List ℤ) (hsA : A.Pairwise (· < ·)) (B : List ℤ) (hsB : B.Pairwise (· < ·))
    (C : List ℤ) (hsC : C.Pairwise (· < ·)),
    μ (normalizedEnd free n (bandSize n))=((incidences n A B C hsA hsB hsC).length : ℤ) ∧
    SourceFiniteData.Normalized μ (av free n) (ae free n) (bv free n) (be free n) (cv free n) (ce free n)
      (tables free n) (rec free n (bandSize n)) (vals free n (bandSize n)) (bandSize n) (bandSize_pos n)
      (classList color x 0 1) (classList color x 1 1) (classList color x 2 (-1))
      A B C hsA hsB hsC ((incidences n A B C hsA hsB hsC).length : ℤ) ∧
    EncodedColorPrimeData.Stored μ (prime free n (bandSize n)) (radix n) (primeWindow n)
      (moduli n A B C hsA hsB hsC)

theorem selected_pos {n : ℕ} {A B C : List ℤ}
    {hsA : A.Pairwise (· < ·)} {hsB : B.Pairwise (· < ·)} {hsC : C.Pairwise (· < ·)} :
    0 < selected n A B C hsA hsB hsC :=
  EncodedColorPrimeCosts.moduli_pos (lt_of_lt_of_le (by decide : 0 < 2) (primeWindow_ge_two n)) _

theorem selected_guard {n : ℕ} {A B C : List ℤ}
    {hsA : A.Pairwise (· < ·)} {hsB : B.Pairwise (· < ·)} {hsC : C.Pairwise (· < ·)}
    (hR : 4 ≤ radix n) : 4*selected n A B C hsA hsB hsC ≤ radix n :=
  EncodedColorPrimeCosts.scheduled_modulus_guard hR

end ThreeSum.EncodedColorPrimeReadyData
end

section
/-! unit: Submission.ThreeSum.EncodedColorWantedData (from Submission/Submission/ThreeSum/EncodedColorWantedData.lean) -/

/-! # Exact reusable memory boundary after the actual wanted-pair output -/

namespace ThreeSum.EncodedColorWantedData

open Light WantedResidueKeys

def nextFree (out M : ℕ) (left right : ℕ → ℤ) (NL NR : ℕ) (shift : ℤ) : ℕ :=
  LightWantedSetup.pairBase out NL NR M+2*total M left right NL NR shift

theorem header_le_nextFree (out M : ℕ) (left right : ℕ → ℤ) (NL NR : ℕ) (shift : ℤ) :
    out+4 ≤ nextFree out M left right NL NR shift := by
  unfold nextFree LightWantedSetup.pairBase LightSourceBucketSetup.next LightWantedSetup.bucketBase
    LightWantedSetup.rightCodes LightWantedSetup.leftCodes
  omega

theorem nextFree_read {μ : ℕ → ℤ} {out M NL NR : ℕ} {left right : ℕ → ℤ} {shift : ℤ}
    (H : LightWantedSetup.Output μ out M left right NL NR shift) :
    μ (out+2)=(nextFree out M left right NL NR shift : ℤ) := H.2.2.1

theorem of_kept {μ ν : ℕ → ℤ} {out M NL NR bound : ℕ} {left right : ℕ → ℤ} {shift : ℤ}
    (H : LightWantedSetup.Output μ out M left right NL NR shift)
    (K : Kept μ ν bound) (hb : nextFree out M left right NL NR shift ≤ bound) :
    LightWantedSetup.Output ν out M left right NL NR shift := by
  have hh := (header_le_nextFree out M left right NL NR shift).trans hb
  obtain ⟨hcount,hpair,hnext,hshift,ps,hlen,hnodup,hmem,hrows⟩ := H
  refine ⟨(K _ (by omega)).trans hcount,(K _ (by omega)).trans hpair,
    (K _ (by omega)).trans hnext,(K _ (by omega)).trans hshift,ps,hlen,hnodup,hmem,?_⟩
  apply hrows.of_kept K
  rw [WantedPairs.cells_length,hlen]
  exact hb

end ThreeSum.EncodedColorWantedData
end

section
/-! unit: Submission.ThreeSum.LightSourceFinitePrepared (from Submission/Submission/ThreeSum/LightSourceFinitePrepared.lean) -/

/-! # Actual source construction from the retained prepared outputs -/

namespace ThreeSum.LightSourceFinitePrepared

open Light GlobalEncoding LocalCoverBounds BlockSourceEncoding SourceFiniteInputs

def args (free base bv be cv ce g p h J cut len : ℕ) : List ℤ :=
  [J,512*h,h,localPrime h,localBucketCap h,cut,modulus h J,
    maps free h,candidates free h,leftCounts free h,rightCounts free h,
    bv,be,cv,ce,g,p,LightGuardedWanted.wantedFree free h J len+3,base,scheduleSize h]

variable {lim : Limits} {P : Program} {d : ℕ}

theorem meets {pMain : ℕ} (R : LightSourceControlsHost.Procs P pMain)
    {μ : ℕ → ℤ} {free base bv be cv ce g p h J cut U M : ℕ} [NeZero M]
    {hg : 0 < g} {originalB originalC B C xs : List ℤ}
    {hsB : B.Pairwise (· < ·)} {hsC : C.Pairwise (· < ·)}
    (hw : (lim.space : ℤ) ≤ lim.word) (hd : d+J*(512*h)+16 ≤ lim.depth)
    (hp : 0 < p) (hcut : cut ≤ J*(512*h))
    (hbv : bv+originalB.length ≤ base) (hcv : cv+originalC.length ≤ base)
    (hbe : be+2 ≤ base) (hce : ce+2 ≤ base)
    (hshiftCell : LightGuardedWanted.wantedFree free h J xs.length+3 < base)
    (hspace : LightSourceControlsHost.space base B.length C.length g p h J cut U M ≤ lim.space)
    (hword : (LightSourceControlsHost.word B.length C.length g p h J cut U M : ℤ) ≤ lim.word)
    (hB : LightBandPreprocessing.Represents μ bv be g hg originalB B hsB)
    (hC : LightBandPreprocessing.Represents μ cv ce g hg originalC C hsC)
    (hboundB : ∀ z ∈ originalB, |z| ≤ (U : ℤ)) (hboundC : ∀ z ∈ originalC, |z| ≤ (U : ℤ))
    (hcover : LightCoverKeyData.Stored μ free h J)
    (hwanted : LightWantedSetup.Output μ (LightGuardedWanted.wantedFree free h J xs.length) M
      (LightGuardedWanted.left p xs) (LightGuardedWanted.right h J)
      (3*xs.length) (LightGuardedWanted.totalKeys h J) (RawAKeyLists.selected M p xs h J)) :
    Meets lim P pMain d (args free base bv be cv ce g p h J cut xs.length) μ
      (LightSourceControlsHost.time B.length C.length g p h J cut U M)
      (fun r ν => SourceFiniteData.Stored ν base g p h J cut B C
        (RawAKeyLists.selected M p xs h J : ℤ) r ∧ LightCoverKeyData.Stored ν free h J ∧ Kept μ ν base) := by
  have hkey : LightCoverKeyData.keyEnd free h J ≤ base := by
    unfold LightGuardedWanted.wantedFree at hshiftCell
    omega
  obtain ⟨hmaps,hcandidates,hleft,hright⟩ := cover_ends free h J
  obtain ⟨hlenB,hcountB⟩ := prepared_headers hB
  obtain ⟨hlenC,hcountC⟩ := prepared_headers hC
  have H := R.meets (μ := μ) (srcL := bv) (headL := be) (srcR := cv) (headR := ce)
    (shiftCell := LightGuardedWanted.wantedFree free h J xs.length+3) (base := base)
    (NL := B.length) (NR := C.length) (g := g) (p := p) (h := h) (J := J) (cut := cut) (U := U) (D := M)
    (maps := maps free h) (candidates := candidates free h) (histL := leftCounts free h) (histR := rightCounts free h)
    (shift := (RawAKeyLists.selected M p xs h J : ℤ)) (fun j => B.getD j 0) (fun j => C.getD j 0)
    hw hd hg hp hcut (by have hl := hB.2.1; omega) (by have hl := hC.2.1; omega)
    hbe hce hshiftCell (hmaps.trans hkey) (hcandidates.trans hkey) (hleft.trans hkey) (hright.trans hkey)
    hspace hword (selected_abs_le M p h J xs) hlenB hlenC hcountB hcountC
    (wanted_shift_read hwanted) (prepared_read hB) (prepared_read hC)
    (prepared_bound hB hboundB) (prepared_bound hC hboundC) (cover_input hcover)
  apply H.mono le_rfl
  intro r ν ⟨hr,hcontrols,hbuckets,hbanks,hkeep⟩
  exact ⟨⟨hr,hcontrols,hbuckets,hbanks⟩,hcover.of_kept (fun a ha => hkeep a (ha.trans_le hkey)),hkeep⟩

end ThreeSum.LightSourceFinitePrepared
end

section
/-! unit: Submission.ThreeSum.LightEncodedColorSources (from Submission/Submission/ThreeSum/LightEncodedColorSources.lean) -/

/-!
# Source banks from the actual cover and wanted output headers

The program reads its reusable destination from wanted+2, reads all local
source controls and pointers from the constructed cover header, computes
localPrime^J with the existing scalar-power procedure, and invokes the
complete shared source host. No source dimension or cover pointer is an
externally supplied control.
-/

namespace ThreeSum.LightEncodedColorSources

open Light GlobalEncoding LocalCoverBounds BlockSourceEncoding SourceFiniteInputs

set_option maxHeartbeats 2600000
set_option maxRecDepth 14000

def sourceBase (free p M h J : ℕ) [NeZero M] (xs : List ℤ) : ℕ :=
  EncodedColorWantedData.nextFree (LightGuardedWanted.wantedFree free h J xs.length) M
    (LightGuardedWanted.left p xs) (LightGuardedWanted.right h J) (3*xs.length)
    (LightGuardedWanted.totalKeys h J) (RawAKeyLists.selected M p xs h J : ℤ)

/-- h,J,cut,B value/header,C value/header,g,P,wanted header,cover header. -/
def body (pPower pSource : ℕ) : Stmt :=
  (Stmt.seq (
  .set 11 (M ((Expr.op Op.add (v 9 ) ( k 2)))) ) (Stmt.seq (
  .set 12 ((Expr.op Op.add (v 9 ) ( k 3))) ) (Stmt.seq (
  .set 13 (M ((Expr.op Op.add (v 10 ) ( k 6)))) ) (Stmt.seq (
  .call pPower [v 13,v 1] 14 ) (Stmt.seq (
  .set 15 (M ((Expr.op Op.add (v 10 ) ( k 8)))) ) (Stmt.seq (
  .set 16 (M ((Expr.op Op.add (v 10 ) ( k 7)))) ) (Stmt.seq (
  .set 17 (M ((Expr.op Op.add (v 10 ) ( k 10)))) ) (Stmt.seq (
  .set 18 (M ((Expr.op Op.add (v 10 ) ( k 12)))) ) (Stmt.seq (
  .set 19 (M ((Expr.op Op.add (v 10 ) ( k 13)))) ) (Stmt.seq (
  .set 20 (M ((Expr.op Op.add (v 10 ) ( k 14)))) ) (Stmt.seq (
  .set 21 (M ((Expr.op Op.add (v 10 ) ( k 15)))) ) (
  .call pSource [v 1,v 15,v 0,v 13,v 16,v 2,v 14,v 18,v 19,v 20,v 21,
    v 3,v 4,v 5,v 6,v 7,v 8,v 12,v 11,v 17] 0
))))))))))))

def program : Program := LightSourceControlsHostProgram.program ++ [body 74 79]

theorem program_length : program.length=81 := rfl

def time (NL NR g p h J cut U M : ℕ) : ℕ :=
  LightNatPower.time J+LightSourceControlsHost.time NL NR g p h J cut U M+1000

variable {lim : Limits} {d : ℕ}

theorem program_meets {μ : ℕ → ℤ} {free bv be cv ce g p M h J cut U : ℕ} [NeZero M]
    {hg : 0 < g} {originalB originalC B C xs : List ℤ}
    {hsB : B.Pairwise (· < ·)} {hsC : C.Pairwise (· < ·)}
    (hw : (lim.space : ℤ) ≤ lim.word) (hd : d+J*(512*h)+17 ≤ lim.depth)
    (hp : 0 < p) (hcut : cut ≤ J*(512*h))
    (hbv : bv+originalB.length ≤ free) (hcv : cv+originalC.length ≤ free)
    (hbe : be+2 ≤ free) (hce : ce+2 ≤ free)
    (hspace : LightSourceControlsHost.space (sourceBase free p M h J xs)
      B.length C.length g p h J cut U M ≤ lim.space)
    (hword : (LightSourceControlsHost.word B.length C.length g p h J cut U M : ℤ) ≤ lim.word)
    (hB : LightBandPreprocessing.Represents μ bv be g hg originalB B hsB)
    (hC : LightBandPreprocessing.Represents μ cv ce g hg originalC C hsC)
    (hboundB : ∀ z ∈ originalB, |z| ≤ (U : ℤ)) (hboundC : ∀ z ∈ originalC, |z| ≤ (U : ℤ))
    (hcover : LightCoverKeyData.Stored μ free h J)
    (hwanted : LightWantedSetup.Output μ (LightGuardedWanted.wantedFree free h J xs.length) M
      (LightGuardedWanted.left p xs) (LightGuardedWanted.right h J)
      (3*xs.length) (LightGuardedWanted.totalKeys h J) (RawAKeyLists.selected M p xs h J)) :
    Meets lim program 80 d [h,J,cut,bv,be,cv,ce,g,p,LightGuardedWanted.wantedFree free h J xs.length,free] μ
      (time B.length C.length g p h J cut U M)
      (fun r ν =>
        SourceFiniteData.Stored ν (sourceBase free p M h J xs) g p h J cut B C
          (RawAKeyLists.selected M p xs h J : ℤ) r ∧
        LightCoverKeyData.Stored ν free h J ∧
        LightWantedSetup.Output ν (LightGuardedWanted.wantedFree free h J xs.length) M
          (LightGuardedWanted.left p xs) (LightGuardedWanted.right h J)
          (3*xs.length) (LightGuardedWanted.totalKeys h J) (RawAKeyLists.selected M p xs h J) ∧
        Kept μ ν (sourceBase free p M h J xs)) := by
  let base := sourceBase free p M h J xs
  let out := LightGuardedWanted.wantedFree free h J xs.length
  have hout : out=LightCoverKeyData.keyEnd free h J+3*xs.length := rfl
  have hheader : out+4 ≤ base := EncodedColorWantedData.header_le_nextFree ..
  have hkey : LightCoverKeyData.keyEnd free h J ≤ base := by omega
  have hfree20 : free+20 ≤ base := (EncodedColorCoverData.header_end free h J).trans hkey
  have hcontrolSpace : LightSourceControls.space (LightSourceControlsHost.sourceBase base) h J ≤ lim.space :=
    (le_max_left _ _).trans hspace
  have hbase : base+3 ≤ lim.space := by
    unfold LightSourceControls.space LightSourceControlsHost.sourceBase at hcontrolSpace
    omega
  have hcontrolWord : (LightSourceControls.word h J cut : ℤ) ≤ lim.word :=
    (Int.ofNat_le.mpr (le_max_left _ _)).trans hword
  have hall (z : ℕ) (hz : z ≤ LightSourceControls.word h J cut) : (z : ℤ) ≤ lim.word :=
    (Int.ofNat_le.mpr hz).trans hcontrolWord
  have hJ := hall J (by unfold LightSourceControls.word; omega)
  have hLP := hall (localPrime h) (by unfold LightSourceControls.word; omega)
  have hL := hall (512*h) (by unfold LightSourceControls.word; omega)
  have hT := hall (scheduleSize h) (by unfold LightSourceControls.word; omega)
  have hMod := hall (modulus h J) (by unfold LightSourceControls.word; omega)
  have hcap : (localBucketCap h : ℤ) ≤ lim.word := by
    have hhost : (LightSourceBandHost.word B.length C.length g p h J U M : ℤ) ≤ lim.word :=
      (Int.ofNat_le.mpr (le_max_right _ _)).trans hword
    have hbanks : (LightSourceBandBanks.word B.length C.length h J : ℤ) ≤ lim.word :=
      (Int.ofNat_le.mpr (le_max_right _ _)).trans hhost
    have hh : (LightSourceBandBankStep.word B.length C.length h J : ℤ) ≤ lim.word :=
      (Int.ofNat_le.mpr (le_max_left _ _)).trans hbanks
    have hsmall : localBucketCap h ≤ LightSourceBandBankStep.word B.length C.length h J := by
      unfold LightSourceBandBankStep.word LightBlockSourceRetainedHost.word
        LightSourcePreparation.word LightSourceMaskFlags.word LightSourceRowFlag.word
      generalize 2^(J*(512*h)+1)=power
      omega
    exact (Int.ofNat_le.mpr hsmall).trans hh
  have hpower (i : ℕ) (hi : i ≤ J) : ((localPrime h^i : ℕ) : ℤ) ≤ lim.word :=
    (Int.ofNat_le.mpr (Nat.pow_le_pow_right (localPrime_pos h) hi)).trans hMod
  obtain ⟨rLP,rCap,rL,rT,rMaps,rCandidates,rLeft,rRight⟩ := EncodedColorCoverData.source_controls hcover
  obtain ⟨eMaps,eCandidates,eLeft,eRight⟩ := cover_ends free h J
  have hmaps : (maps free h : ℤ) ≤ lim.word :=
    (Int.ofNat_le.mpr (show maps free h ≤ lim.space by omega)).trans hw
  have hcandidates : (candidates free h : ℤ) ≤ lim.word :=
    (Int.ofNat_le.mpr (show candidates free h ≤ lim.space by omega)).trans hw
  have hleft : (leftCounts free h : ℤ) ≤ lim.word :=
    (Int.ofNat_le.mpr (show leftCounts free h ≤ lim.space by omega)).trans hw
  have hright : (rightCounts free h : ℤ) ≤ lim.word :=
    (Int.ofNat_le.mpr (show rightCounts free h ≤ lim.space by omega)).trans hw
  have readBase : μ (out+2)=(base : ℤ) := EncodedColorWantedData.nextFree_read hwanted
  have readBaseRuntime : μ (((LightGuardedWanted.wantedFree free h J xs.length : ℤ)+2).toNat)=
      (base : ℤ) := by
    rw [show ((LightGuardedWanted.wantedFree free h J xs.length : ℤ)+2).toNat=out+2 by
      dsimp only [out]; omega]
    exact readBase
  have addFree6 : ((free : ℤ)+6).toNat=free+6 := by omega
  have addFree7 : ((free : ℤ)+7).toNat=free+7 := by omega
  have addFree8 : ((free : ℤ)+8).toNat=free+8 := by omega
  have addFree10 : ((free : ℤ)+10).toNat=free+10 := by omega
  have addFree12 : ((free : ℤ)+12).toNat=free+12 := by omega
  have addFree13 : ((free : ℤ)+13).toNat=free+13 := by omega
  have addFree14 : ((free : ℤ)+14).toNat=free+14 := by omega
  have addFree15 : ((free : ℤ)+15).toNat=free+15 := by omega
  apply Meets.of_body (p := 80) (by rfl : program[80]?=some (body 74 79))
  unfold body time
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.setToThen (base : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, readBaseRuntime, ]; first | omega | (ring_nf; omega)) | omega | (simp [readBaseRuntime] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, readBaseRuntime] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.setToThen (out+3 : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.setToThen (localPrime h : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, rLP, addFree6, ]; first | omega | (ring_nf; omega)) | omega | (simp [rLP, addFree6] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, rLP, addFree6] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      first
        | refine Ends.callToThen ((LightNatPower.meets (d := d+1) (by rfl : program[74]?=some LightNatPower.body) μ hJ hpower) _ (by omega)) ?_ ?_ ?_ ?_
        | refine Ends.callToThen (LightNatPower.meets (d := d+1) (by rfl : program[74]?=some LightNatPower.body) μ hJ hpower) ?_ ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => omega
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
      on_goal -1 => (rintro rMod ν₀ ⟨hrMod,hmem⟩; try with_unfolding_none refine Ends.skip ?_))
  subst ν₀
  have hrMod' : rMod=(modulus h J : ℤ) := hrMod
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.setToThen (512*h : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, rL, addFree8, ]; first | omega | (ring_nf; omega)) | omega | (simp [rL, addFree8] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, rL, addFree8] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.setToThen (localBucketCap h : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, rCap, addFree7, ]; first | omega | (ring_nf; omega)) | omega | (simp [rCap, addFree7] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, rCap, addFree7] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.setToThen (scheduleSize h : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, rT, addFree10, ]; first | omega | (ring_nf; omega)) | omega | (simp [rT, addFree10] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, rT, addFree10] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.setToThen (maps free h : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, rMaps, addFree12, ]; first | omega | (ring_nf; omega)) | omega | (simp [rMaps, addFree12] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, rMaps, addFree12] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.setToThen (candidates free h : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, rCandidates, addFree13, ]; first | omega | (ring_nf; omega)) | omega | (simp [rCandidates, addFree13] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, rCandidates, addFree13] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.setToThen (leftCounts free h : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, rLeft, addFree14, ]; first | omega | (ring_nf; omega)) | omega | (simp [rLeft, addFree14] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, rLeft, addFree14] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.setToThen (rightCounts free h : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, rRight, addFree15, ]; first | omega | (ring_nf; omega)) | omega | (simp [rRight, addFree15] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, rRight, addFree15] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
  have hSource := (LightSourceFinitePrepared.meets LightSourceControlsHostProgram.programProcs
    (d := d+1) (μ := μ) (free := free) (base := base) (p := p) (h := h) (J := J) (cut := cut) (U := U) (M := M)
    (xs := xs) hw (by omega) hp hcut (by omega) (by omega) (by omega) (by omega)
    (by change out+3 < base; omega) hspace hword hB hC hboundB hboundC hcover hwanted).append [body 74 79]
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      first
        | refine Ends.callToThen (hSource _ (by omega)) ?_ ?_ ?_ ?_
        | refine Ends.callToThen hSource ?_ ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, LightSourceFinitePrepared.args, hrMod', ]; first | omega | (ring_nf; omega)) | omega | (simp [LightSourceFinitePrepared.args, hrMod'] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => omega
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, LightSourceFinitePrepared.args, hrMod'] <;> omega)
      on_goal -1 => (rintro r ν ⟨sources,cover,kept⟩; try with_unfolding_none refine Ends.skip ?_))
  exact ⟨sources,cover,EncodedColorWantedData.of_kept hwanted kept le_rfl,kept⟩

end ThreeSum.LightEncodedColorSources
end

section
/-! unit: Submission.ThreeSum.SourceControlCosts (from Submission/Submission/ThreeSum/SourceControlCosts.lean) -/

/-! # Finite cost of computed source controls and their full host -/

namespace ThreeSum.SourceControlCosts

open Scales TrimScales StageBounds CostLedger BandScales

def factor (h J : ℕ) : ℕ :=
  1400*(J*(512*h)+1)^2+20*J+
    14*Nat.log 2 ((512*h)*LocalCoverBounds.localPrime h+1)+
    14*Nat.log 2 (LightBlockSourceBuild.endpointBound h J+1)+2044

theorem time_bound (h J : ℕ) : LightSourceControls.time h J ≤ factor h J := by
  have hd := LightDownsetSize.time_bound (J*(512*h))
  unfold LightSourceControls.time LightNatPower.time Light.log2Time factor
  omega

theorem span_word_bound {J W K S logP logE : ℕ} (hS : 0 < S) :
    SourceControlLayout.word J W K S logP logE ≤
      9*SourceControlLayout.span J W K S logP logE+30 := by
  have hstride : SourceControlLayout.stride W K ≤ S*SourceControlLayout.stride W K :=
    Nat.le_mul_of_pos_left _ hS
  have hstridePos : 0 < SourceControlLayout.stride W K := by unfold SourceControlLayout.stride; omega
  have hScount : S ≤ S*SourceControlLayout.stride W K := Nat.le_mul_of_pos_right _ hstridePos
  have hJ : J ≤ SourceControlLayout.scratch J W logP logE :=
    (Nat.le_succ _).trans (le_max_right _ _)
  have hP : logP ≤ SourceControlLayout.scratch J W logP logE :=
    (Nat.le_add_right _ _).trans ((le_max_right _ _).trans (le_max_left _ _))
  have hE : logE ≤ SourceControlLayout.scratch J W logP logE :=
    (Nat.le_add_right _ _).trans ((le_max_right _ _).trans ((le_max_left _ _).trans (le_max_left _ _)))
  have hquad : (W+1)^2 ≤ SourceControlLayout.scratch J W logP logE :=
    (Nat.le_add_right _ _).trans ((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_left _ _)))
  unfold SourceControlLayout.word SourceControlLayout.span
  omega

theorem time_le_encoderCount {NL NR n p U D : ℕ} (hn : 0 < n) (hNL : NL ≤ n) (hNR : NR ≤ n) :
    LightSourceControlsHost.time NL NR (bandSize n) p
      (microHalf (inputBits n)) (blockCount (inputBits n)) (mu n) U D ≤
      (LightBlockSourceCatalogProgram.factor (microHalf (inputBits n)) (blockCount (inputBits n))*(256*mu n+2)+
        2032*(Nat.log 2 (U+1)+Nat.log 2 (p+D+1)+1)+
        factor (microHalf (inputBits n)) (blockCount (inputBits n))+5705)*encoderCount n+4859 := by
  have hs := SourceBandHostCosts.time_le_encoderCount (p := p) (U := U) (D := D) hn hNL hNR
  have hc := time_bound (microHalf (inputBits n)) (blockCount (inputBits n))
  have he : 0 < encoderCount n := hn.trans_le (SourceBandCosts.input_le_encoderCount n)
  have hm := Nat.le_mul_of_pos_right
    (factor (microHalf (inputBits n)) (blockCount (inputBits n))+500) he
  unfold LightSourceControlsHost.time
  nlinarith

theorem finish_le_encoderCount {base NL NR n : ℕ} (hn : 0 < n) (hNL : NL ≤ n) (hNR : NR ≤ n) :
    LightSourceControlsHost.finish base NL NR (bandSize n)
      (microHalf (inputBits n)) (blockCount (inputBits n)) (mu n) ≤
      base+(29+blockCount (inputBits n)+SourceBandBanksCosts.storageFactor n)*encoderCount n+17 := by
  have hs := SourceBandHostCosts.finish_le_encoderCount (base := base+3) hn hNL hNR
  unfold LightSourceControlsHost.finish LightSourceControlsHost.sourceBase
  omega

theorem space_le_encoderCount {base NL NR n p U D : ℕ} (hn : 0 < n) (hNL : NL ≤ n) (hNR : NR ≤ n) :
    LightSourceControlsHost.space base NL NR (bandSize n) p
      (microHalf (inputBits n)) (blockCount (inputBits n)) (mu n) U D ≤
      base+(29+blockCount (inputBits n)+SourceBandBanksCosts.storageFactor n+
          (256*mu n+1)^2+(256*mu n+1))*encoderCount n+
        Nat.log 2 (scheduleCount n+1)+
        max (Nat.log 2 (U+1)+2) (Nat.log 2 (p+D+1)+2)+19 := by
  have hs := SourceBandHostCosts.space_le_encoderCount (base := base+3) (p := p) (U := U) (D := D) hn hNL hNR
  have he : 0 < encoderCount n := hn.trans_le (SourceBandCosts.input_le_encoderCount n)
  have hp := Nat.le_mul_of_pos_right ((256*mu n+1)^2+(256*mu n+1)) he
  have hlog : 0 ≤ Nat.log 2 (scheduleCount n+1) := Nat.zero_le _
  have hlogs : 0 ≤ max (Nat.log 2 (U+1)+2) (Nat.log 2 (p+D+1)+2) := Nat.zero_le _
  unfold LightSourceControlsHost.space LightSourceControlsHost.sourceBase
  apply max_le
  · unfold LightSourceControls.space LightPascal.tableSize
    rw [BlockSourceSharing.width_eq]
    nlinarith
  · nlinarith

end ThreeSum.SourceControlCosts
end

section
/-! unit: Submission.ThreeSum.SourceFiniteCosts (from Submission/Submission/ThreeSum/SourceFiniteCosts.lean) -/

/-! # Uniform original-size budgets for the finite normalized source host -/

namespace ThreeSum.SourceFiniteCosts

open Scales TrimScales StageBounds CostLedger BandScales

def time (n p U D : ℕ) : ℕ :=
  (LightBlockSourceCatalogProgram.factor (microHalf (inputBits n)) (blockCount (inputBits n))*(256*mu n+2)+
    2032*(Nat.log 2 (U+1)+Nat.log 2 (p+D+1)+1)+
    SourceControlCosts.factor (microHalf (inputBits n)) (blockCount (inputBits n))+5705)*encoderCount n+4859

def space (base n p U D : ℕ) : ℕ :=
  base+(29+blockCount (inputBits n)+SourceBandBanksCosts.storageFactor n+
      (256*mu n+1)^2+(256*mu n+1))*encoderCount n+
    Nat.log 2 (scheduleCount n+1)+
    max (Nat.log 2 (U+1)+2) (Nat.log 2 (p+D+1)+2)+19

def finish (base n : ℕ) : ℕ :=
  base+(29+blockCount (inputBits n)+SourceBandBanksCosts.storageFactor n)*encoderCount n+17

def word (n p U D : ℕ) : ℕ :=
  LightSourceControlsHost.word n n (bandSize n) p
    (microHalf (inputBits n)) (blockCount (inputBits n)) (mu n) U D

theorem word_mono {NL NR NL' NR' g p h J cut U D : ℕ} (hl : NL ≤ NL') (hr : NR ≤ NR') :
    LightSourceControlsHost.word NL NR g p h J cut U D ≤
      LightSourceControlsHost.word NL' NR' g p h J cut U D := by
  have hs := SourceBandBankLayout.word_mono (h := h) (J := J) hl hr
  unfold LightSourceControlsHost.word LightSourceBandHost.word LightSourceBandPair.word
    LightSourceBandStep.word LightSourceBandBanks.word LightSourceBandBankStep.word
  omega

theorem time_le {NL NR n p U D : ℕ} (hn : 0 < n) (hNL : NL ≤ n) (hNR : NR ≤ n) :
    LightSourceControlsHost.time NL NR (bandSize n) p
      (microHalf (inputBits n)) (blockCount (inputBits n)) (mu n) U D ≤ time n p U D :=
  SourceControlCosts.time_le_encoderCount hn hNL hNR

theorem space_le {base NL NR n p U D : ℕ} (hn : 0 < n) (hNL : NL ≤ n) (hNR : NR ≤ n) :
    LightSourceControlsHost.space base NL NR (bandSize n) p
      (microHalf (inputBits n)) (blockCount (inputBits n)) (mu n) U D ≤ space base n p U D :=
  SourceControlCosts.space_le_encoderCount hn hNL hNR

theorem finish_le {base NL NR n : ℕ} (hn : 0 < n) (hNL : NL ≤ n) (hNR : NR ≤ n) :
    LightSourceControlsHost.finish base NL NR (bandSize n)
      (microHalf (inputBits n)) (blockCount (inputBits n)) (mu n) ≤ finish base n :=
  SourceControlCosts.finish_le_encoderCount hn hNL hNR

theorem word_le {NL NR n p U D : ℕ} (hNL : NL ≤ n) (hNR : NR ≤ n) :
    LightSourceControlsHost.word NL NR (bandSize n) p
      (microHalf (inputBits n)) (blockCount (inputBits n)) (mu n) U D ≤ word n p U D :=
  word_mono hNL hNR

end ThreeSum.SourceFiniteCosts
end

section
/-! unit: Submission.ThreeSum.EncodedColorSourcesCosts (from Submission/Submission/ThreeSum/EncodedColorSourcesCosts.lean) -/

/-! # Original-size resource envelope for the actual source-header adapter -/

namespace ThreeSum.EncodedColorSourcesCosts

open Scales TrimScales BandScales

def time (n p U M : ℕ) : ℕ :=
  LightNatPower.time (blockCount (inputBits n))+SourceFiniteCosts.time n p U M+1000

theorem time_le {NL NR n p U M : ℕ} (hn : 0 < n) (hL : NL ≤ n) (hR : NR ≤ n) :
    LightEncodedColorSources.time NL NR (bandSize n) p (microHalf (inputBits n))
      (blockCount (inputBits n)) (mu n) U M ≤ time n p U M := by
  have h := SourceFiniteCosts.time_le (p := p) (U := U) (D := M) hn hL hR
  unfold LightEncodedColorSources.time time
  omega

theorem time_eq (n p U M : ℕ) :
    time n p U M=SourceFiniteCosts.time n p U M+20*blockCount (inputBits n)+1020 := by
  unfold time LightNatPower.time
  omega

end ThreeSum.EncodedColorSourcesCosts
end

section
/-! unit: Submission.ThreeSum.LightEncodedColorFiniteSources (from Submission/Submission/ThreeSum/LightEncodedColorFiniteSources.lean) -/

/-! # Retained finite normalization and actual source controls in one contract -/

namespace ThreeSum.LightEncodedColorFiniteSources

open Light Scales TrimScales BandScales

def base (free n p M : ℕ) [NeZero M] (xs : List ℤ) : ℕ :=
  LightEncodedColorSources.sourceBase free p M (microHalf (inputBits n))
    (blockCount (inputBits n)) xs

def args (free bv be cv ce n p len : ℕ) : List ℤ :=
  [microHalf (inputBits n),blockCount (inputBits n),mu n,bv,be,cv,ce,bandSize n,p,
    LightGuardedWanted.wantedFree free (microHalf (inputBits n)) (blockCount (inputBits n)) len,free]

theorem free_le_base (free n p M : ℕ) [NeZero M] (xs : List ℤ) : free ≤ base free n p M xs := by
  have h := EncodedColorWantedData.header_le_nextFree
    (LightGuardedWanted.wantedFree free (microHalf (inputBits n)) (blockCount (inputBits n)) xs.length)
    M (LightGuardedWanted.left p xs)
    (LightGuardedWanted.right (microHalf (inputBits n)) (blockCount (inputBits n)))
    (3*xs.length) (LightGuardedWanted.totalKeys (microHalf (inputBits n)) (blockCount (inputBits n)))
    (RawAKeyLists.selected M p xs (microHalf (inputBits n)) (blockCount (inputBits n)) : ℤ)
  have hk := EncodedColorCoverData.header_end free (microHalf (inputBits n)) (blockCount (inputBits n))
  change _ ≤ base free n p M xs at h
  unfold LightGuardedWanted.wantedFree at h
  omega

variable {lim : Limits} {d : ℕ}

theorem program_meets {μ : ℕ → ℤ} {free av ae bv be cv ce tables rec vals n p U M : ℕ} [NeZero M]
    {originalA originalB originalC A B C xs : List ℤ}
    {hsA : A.Pairwise (· < ·)} {hsB : B.Pairwise (· < ·)} {hsC : C.Pairwise (· < ·)} {rA : ℤ}
    (hw : (lim.space : ℤ) ≤ lim.word) (hd : d+256*mu n+17 ≤ lim.depth) (hn : 0 < n) (hp : 0 < p)
    (hA : originalA.length ≤ n) (hB : originalB.length ≤ n) (hC : originalC.length ≤ n)
    (hav : av+n ≤ free) (hae : ae+2+2*n ≤ free)
    (hbv : bv+n ≤ free) (hbe : be+2+2*n ≤ free)
    (hcv : cv+n ≤ free) (hce : ce+2+2*n ≤ free)
    (htables : tables+ColorBandBounds.count n (bandSize n) ≤ free)
    (hrecords : rec+4*ColorBandBounds.count n (bandSize n) ≤ free)
    (hcatalog : LightBandRawA.space vals (ColorBandBounds.count n (bandSize n)) (bandSize n) ≤ free)
    (hspace : SourceFiniteCosts.space (base free n p M xs) n p U M ≤ lim.space)
    (hword : (SourceFiniteCosts.word n p U M : ℤ) ≤ lim.word)
    (hboundB : ∀ z ∈ originalB, |z| ≤ (U : ℤ)) (hboundC : ∀ z ∈ originalC, |z| ≤ (U : ℤ))
    (H : SourceFiniteData.Normalized μ av ae bv be cv ce tables rec vals (bandSize n) (bandSize_pos n)
      originalA originalB originalC A B C hsA hsB hsC rA)
    (hcover : LightCoverKeyData.Stored μ free (microHalf (inputBits n)) (blockCount (inputBits n)))
    (hwanted : LightWantedSetup.Output μ
      (LightGuardedWanted.wantedFree free (microHalf (inputBits n)) (blockCount (inputBits n)) xs.length) M
      (LightGuardedWanted.left p xs) (LightGuardedWanted.right (microHalf (inputBits n)) (blockCount (inputBits n)))
      (3*xs.length) (LightGuardedWanted.totalKeys (microHalf (inputBits n)) (blockCount (inputBits n)))
      (RawAKeyLists.selected M p xs (microHalf (inputBits n)) (blockCount (inputBits n)))) :
    Meets lim LightEncodedColorSources.program 80 d (args free bv be cv ce n p xs.length) μ
      (EncodedColorSourcesCosts.time n p U M)
      (fun r ν =>
        SourceFiniteData.Normalized ν av ae bv be cv ce tables rec vals (bandSize n) (bandSize_pos n)
          originalA originalB originalC A B C hsA hsB hsC rA ∧
        SourceFiniteData.Stored ν (base free n p M xs) (bandSize n) p
          (microHalf (inputBits n)) (blockCount (inputBits n)) (mu n) B C
          (RawAKeyLists.selected M p xs (microHalf (inputBits n)) (blockCount (inputBits n)) : ℤ) r ∧
        LightCoverKeyData.Stored ν free (microHalf (inputBits n)) (blockCount (inputBits n)) ∧
        LightWantedSetup.Output ν
          (LightGuardedWanted.wantedFree free (microHalf (inputBits n)) (blockCount (inputBits n)) xs.length) M
          (LightGuardedWanted.left p xs) (LightGuardedWanted.right (microHalf (inputBits n)) (blockCount (inputBits n)))
          (3*xs.length) (LightGuardedWanted.totalKeys (microHalf (inputBits n)) (blockCount (inputBits n)))
          (RawAKeyLists.selected M p xs (microHalf (inputBits n)) (blockCount (inputBits n))) ∧
        Kept μ ν (base free n p M xs)) := by
  have repB := H.2.2.1
  have repC := H.2.2.2.1
  have hnB : B.length ≤ n := repB.2.1.trans hB
  have hnC : C.length ≤ n := repC.2.1.trans hC
  have hbase := free_le_base free n p M xs
  have hdepth : d+blockCount (inputBits n)*(512*microHalf (inputBits n))+17 ≤ lim.depth := by
    rwa [BlockSourceSharing.width_eq]
  have hcut : mu n ≤ blockCount (inputBits n)*(512*microHalf (inputBits n)) := by
    rw [BlockSourceSharing.width_eq]
    omega
  have hs := (SourceFiniteCosts.space_le (base := base free n p M xs) (p := p) (U := U) (D := M)
    hn hnB hnC).trans hspace
  have hw' : (LightSourceControlsHost.word B.length C.length (bandSize n) p
      (microHalf (inputBits n)) (blockCount (inputBits n)) (mu n) U M : ℤ) ≤ lim.word :=
    (Int.ofNat_le.mpr (SourceFiniteCosts.word_le hnB hnC)).trans hword
  have run := LightEncodedColorSources.program_meets (μ := μ) (free := free)
    (p := p) (h := microHalf (inputBits n)) (J := blockCount (inputBits n)) (cut := mu n) (U := U) (M := M)
    (xs := xs) hw hdepth hp hcut (by omega) (by omega) (by omega) (by omega) hs hw'
    repB repC hboundB hboundC hcover hwanted
  apply run.mono (EncodedColorSourcesCosts.time_le hn hnB hnC)
  intro r ν ⟨sources,cover,wanted,kept⟩
  exact ⟨H.keep kept hA hB hC (hav.trans hbase) (hae.trans hbase) (hbv.trans hbase) (hbe.trans hbase)
    (hcv.trans hbase) (hce.trans hbase) (htables.trans hbase) (hrecords.trans hbase) (hcatalog.trans hbase),
    sources,cover,wanted,kept⟩

end ThreeSum.LightEncodedColorFiniteSources
end

section
/-! unit: Submission.ThreeSum.LightEncodedColorWantedSources (from Submission/Submission/ThreeSum/LightEncodedColorWantedSources.lean) -/

/-! # Execute wanted records and shared original source banks consecutively -/

namespace ThreeSum.LightEncodedColorWantedSources

open Light Scales TrimScales BandScales

set_option maxHeartbeats 2500000
set_option maxRecDepth 13000

/-- h,J,cut,A-incidences,length,P,M,cover base,B value/header,C value/header,g. -/
def body (pWanted pSources : ℕ) : Stmt :=
  (Stmt.seq (
  .call pWanted [v 0,v 1,v 3,v 4,v 5,v 6,v 7] 13 ) (
  .call pSources [v 0,v 1,v 2,v 8,v 9,v 10,v 11,v 12,v 5,v 13,v 7] 0
))

def joined : Program := ReportingHostRelocation.program LightGuardedWanted.program LightEncodedColorSources.program
def program : Program := joined ++ [body 98 179]

theorem program_length : program.length=181 := rfl

def args (a free bv be cv ce n p M len : ℕ) : List ℤ :=
  [microHalf (inputBits n),blockCount (inputBits n),mu n,a,len,p,M,free,bv,be,cv,ce,bandSize n]

def time (n p M U : ℕ) [NeZero M] (xs : List ℤ) : ℕ :=
  LightGuardedWanted.time p M (microHalf (inputBits n)) (blockCount (inputBits n)) U xs+
    EncodedColorSourcesCosts.time n p U M+400

def space (free n p M U : ℕ) [NeZero M] (xs : List ℤ) : ℕ :=
  max (LightGuardedWanted.space free p M (microHalf (inputBits n)) (blockCount (inputBits n)) U xs)
    (SourceFiniteCosts.space (LightEncodedColorFiniteSources.base free n p M xs) n p U M)

def word (n p M U len : ℕ) : ℕ :=
  max (LightGuardedWanted.word p M (microHalf (inputBits n)) (blockCount (inputBits n)) U len)
    (SourceFiniteCosts.word n p U M)

def depth (n M len : ℕ) : ℕ :=
  max (512*microHalf (inputBits n)+blockCount (inputBits n)+Nat.clog 2 M+3*len+13)
    (256*mu n+18)

variable {lim : Limits} {d : ℕ}

theorem program_meets {μ : ℕ → ℤ} {a free av ae bv be cv ce tables rec vals n p U M : ℕ} [NeZero M]
    {originalA originalB originalC A B C xs : List ℤ}
    {hsA : A.Pairwise (· < ·)} {hsB : B.Pairwise (· < ·)} {hsC : C.Pairwise (· < ·)} {rA : ℤ}
    (hw : (lim.space : ℤ) ≤ lim.word) (hd : d+depth n M xs.length ≤ lim.depth)
    (hn : 0 < n) (hp : 0 < p)
    (hA : originalA.length ≤ n) (hB : originalB.length ≤ n) (hC : originalC.length ≤ n)
    (ha : a+xs.length ≤ free)
    (hav : av+n ≤ free) (hae : ae+2+2*n ≤ free)
    (hbv : bv+n ≤ free) (hbe : be+2+2*n ≤ free)
    (hcv : cv+n ≤ free) (hce : ce+2+2*n ≤ free)
    (htables : tables+ColorBandBounds.count n (bandSize n) ≤ free)
    (hrecords : rec+4*ColorBandBounds.count n (bandSize n) ≤ free)
    (hcatalog : LightBandRawA.space vals (ColorBandBounds.count n (bandSize n)) (bandSize n) ≤ free)
    (hspace : space free n p M U xs ≤ lim.space)
    (hword : (word n p M U xs.length : ℤ) ≤ lim.word)
    (hread : Seg μ a xs) (hvalues : ∀ z ∈ xs, |z| ≤ (U : ℤ))
    (hboundB : ∀ z ∈ originalB, |z| ≤ (U : ℤ)) (hboundC : ∀ z ∈ originalC, |z| ≤ (U : ℤ))
    (H : SourceFiniteData.Normalized μ av ae bv be cv ce tables rec vals (bandSize n) (bandSize_pos n)
      originalA originalB originalC A B C hsA hsB hsC rA) :
    Meets lim program 180 d (args a free bv be cv ce n p M xs.length) μ (time n p M U xs)
      (fun r ν =>
        SourceFiniteData.Normalized ν av ae bv be cv ce tables rec vals (bandSize n) (bandSize_pos n)
          originalA originalB originalC A B C hsA hsB hsC rA ∧
        SourceFiniteData.Stored ν (LightEncodedColorFiniteSources.base free n p M xs) (bandSize n) p
          (microHalf (inputBits n)) (blockCount (inputBits n)) (mu n) B C
          (RawAKeyLists.selected M p xs (microHalf (inputBits n)) (blockCount (inputBits n)) : ℤ) r ∧
        LightCoverKeyData.Stored ν free (microHalf (inputBits n)) (blockCount (inputBits n)) ∧
        LightWantedSetup.Output ν
          (LightGuardedWanted.wantedFree free (microHalf (inputBits n)) (blockCount (inputBits n)) xs.length) M
          (LightGuardedWanted.left p xs) (LightGuardedWanted.right (microHalf (inputBits n)) (blockCount (inputBits n)))
          (3*xs.length) (LightGuardedWanted.totalKeys (microHalf (inputBits n)) (blockCount (inputBits n)))
          (RawAKeyLists.selected M p xs (microHalf (inputBits n)) (blockCount (inputBits n))) ∧
        M*(ν (LightGuardedWanted.wantedFree free (microHalf (inputBits n)) (blockCount (inputBits n)) xs.length)).toNat ≤
          3*xs.length*LightGuardedWanted.totalKeys (microHalf (inputBits n)) (blockCount (inputBits n)) ∧
        Seg ν (LightCoverKeyData.keyEnd free (microHalf (inputBits n)) (blockCount (inputBits n)))
          (RawAKeyLists.keys p xs) ∧ Kept μ ν free) := by
  have hsWanted : LightGuardedWanted.space free p M (microHalf (inputBits n))
      (blockCount (inputBits n)) U xs ≤ lim.space := (le_max_left _ _).trans hspace
  have hsSource : SourceFiniteCosts.space (LightEncodedColorFiniteSources.base free n p M xs) n p U M ≤
      lim.space := (le_max_right _ _).trans hspace
  have hwWanted : (LightGuardedWanted.word p M (microHalf (inputBits n))
      (blockCount (inputBits n)) U xs.length : ℤ) ≤ lim.word :=
    (Int.ofNat_le.mpr (le_max_left _ _)).trans hword
  have hwSource : (SourceFiniteCosts.word n p U M : ℤ) ≤ lim.word :=
    (Int.ofNat_le.mpr (le_max_right _ _)).trans hword
  have hdWanted : d+1+512*microHalf (inputBits n)+blockCount (inputBits n)+Nat.clog 2 M+3*xs.length+12 ≤
      lim.depth := by unfold depth at hd; omega
  have hdSource : d+1+256*mu n+17 ≤ lim.depth := by unfold depth at hd; omega
  have hbase := LightEncodedColorFiniteSources.free_le_base free n p M xs
  have hheader : LightGuardedWanted.wantedFree free (microHalf (inputBits n))
      (blockCount (inputBits n)) xs.length+4 ≤ LightEncodedColorFiniteSources.base free n p M xs :=
    EncodedColorWantedData.header_le_nextFree ..
  apply Meets.of_body (p := 180) (by rfl : program[180]?=some (body 98 179))
  unfold body args time
  have hWanted := ((LightGuardedWanted.program_meets (d := d+1) (μ := μ) (a := a) (free := free)
    xs hw hp ha hsWanted hwWanted hdWanted hread hvalues).append
      (LightEncodedColorSources.program.map (ReportingHostRelocation.relocate 99))).append [body 98 179]
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      first
        | refine Ends.callToThen (hWanted _ (by omega)) ?_ ?_ ?_ ?_
        | refine Ends.callToThen hWanted ?_ ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => omega
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
      on_goal -1 => (rintro out μ₁ ⟨hout,wanted,hcount,cover,lifts,kept⟩; try with_unfolding_none refine Ends.skip ?_))
  have H₁ := H.keep kept hA hB hC hav hae hbv hbe hcv hce htables hrecords hcatalog
  have hSources := (ReportingHostRelocation.meets
    (LightEncodedColorFiniteSources.program_meets (d := d+1) (μ := μ₁) (free := free) (p := p) (U := U) (M := M)
      (xs := xs) hw hdSource hn hp hA hB hC hav hae hbv hbe hcv hce htables hrecords hcatalog
      hsSource hwSource hboundB hboundC H₁ cover wanted) LightGuardedWanted.program).append [body 98 179]
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      first
        | refine Ends.callToThen (hSources _ (by omega)) ?_ ?_ ?_ ?_
        | refine Ends.callToThen hSources ?_ ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, LightEncodedColorFiniteSources.args, hout, ]; first | omega | (ring_nf; omega)) | omega | (simp [LightEncodedColorFiniteSources.args, hout] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => omega
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, LightEncodedColorFiniteSources.args, hout] <;> omega)
      on_goal -1 => (rintro r ν ⟨normalized,sources,cover',wanted',kept'⟩; try with_unfolding_none refine Ends.skip ?_))
  refine ⟨normalized,sources,cover',wanted',?_,?_,?_⟩
  · dsimp only
    rw [kept' _ (by omega)]
    exact hcount
  · apply lifts.of_kept kept'
    rw [RawAKeyLists.keys_length]
    unfold LightGuardedWanted.wantedFree at hheader
    omega
  · intro q hq
    exact (kept' q (hq.trans_le hbase)).trans (kept q hq)

end ThreeSum.LightEncodedColorWantedSources
end

section
/-! unit: Submission.ThreeSum.EncodedColorSourceRetention (from Submission/Submission/ThreeSum/EncodedColorSourceRetention.lean) -/

/-! # Keep the complete finite source catalog below its exact returned end -/

namespace ThreeSum.SourceFiniteData

open Light

theorem source_ends (base NL NR g h J cut : ℕ) :
    base+3 ≤ LightSourceControlsHost.finish base NL NR g h J cut ∧
    SourceBandPairData.next (LightSourceControlsHost.sourceBase base) NL NR g
      (BlockSourceEncoding.modulus h J) ≤ LightSourceControlsHost.finish base NL NR g h J cut ∧
    LightSourceBandHost.bankHeader (LightSourceControlsHost.sourceBase base) NL NR g h J+5 ≤
      LightSourceControlsHost.finish base NL NR g h J cut := by
  have ho := SourceBandPairData.ordered (LightSourceControlsHost.sourceBase base)
    NL NR g (BlockSourceEncoding.modulus h J)
  unfold LightSourceControlsHost.finish LightSourceBandHost.finish SourceBandBankData.finish
    SourceBandBankLayout.baseAt SourceBandBankData.first LightSourceBandHost.bankHeader
    LightSourceBandHost.occurrenceBase LightSourceControlsHost.sourceBase
  unfold SourceBandPairData.leftBase LightSourceControlsHost.sourceBase at ho
  omega

theorem Stored.of_kept {μ ν : ℕ → ℤ} {base g p h J cut bound : ℕ} {B C : List ℤ} {shift r : ℤ}
    (H : Stored μ base g p h J cut B C shift r)
    (K : Kept μ ν bound)
    (hb : LightSourceControlsHost.finish base B.length C.length g h J cut ≤ bound) :
    Stored ν base g p h J cut B C shift r := by
  obtain ⟨hcontrol,hpair,_⟩ := source_ends base B.length C.length g h J cut
  refine ⟨H.returned,?_,?_,?_⟩
  · exact H.controls.of_kept K (by simpa [SourceControlLayout.values] using hcontrol.trans hb)
  · exact H.buckets.of_kept (BlockSourceEncoding.modulus_pos h J) K (hpair.trans hb)
  · exact H.banks.of_kept K le_rfl hb

end ThreeSum.SourceFiniteData
end

section
/-! unit: Submission.ThreeSum.LightEncodedColorResult (from Submission/Submission/ThreeSum/LightEncodedColorResult.lean) -/

/-! # Write the compact selected-color result after all retained source data -/

namespace ThreeSum.LightEncodedColorResult

open Light

def values (prime cover wanted controls bank out len p : ℕ) : List ℤ :=
  [prime,cover,wanted,controls,bank,out+8,len,p]

def body : Stmt :=
  (Stmt.seq (
  .set 8 ((Expr.op Op.add (v 5 ) ( k 8))) ) (Stmt.seq (
  .store (v 5) (v 0) ) (Stmt.seq (
  .store ((Expr.op Op.add (v 5 ) ( k 1))) (v 1) ) (Stmt.seq (
  .store ((Expr.op Op.add (v 5 ) ( k 2))) (v 2) ) (Stmt.seq (
  .store ((Expr.op Op.add (v 5 ) ( k 3))) (v 3) ) (Stmt.seq (
  .store ((Expr.op Op.add (v 5 ) ( k 4))) (v 4) ) (Stmt.seq (
  .store ((Expr.op Op.add (v 5 ) ( k 5))) (v 8) ) (Stmt.seq (
  .store ((Expr.op Op.add (v 5 ) ( k 6))) (v 6) ) (Stmt.seq (
  .store ((Expr.op Op.add (v 5 ) ( k 7))) (v 7) ) (
  .set 0 (v 5)
))))))))))

def memory (μ : ℕ → ℤ) (prime cover wanted controls bank out len p : ℕ) : ℕ → ℤ :=
  Function.update (Function.update (Function.update (Function.update
    (Function.update (Function.update (Function.update (Function.update μ out (prime : ℤ))
      (out+1) cover) (out+2) wanted) (out+3) controls) (out+4) bank) (out+5) (out+8)) (out+6) len) (out+7) p

theorem memory_kept (μ : ℕ → ℤ) (prime cover wanted controls bank out len p : ℕ) :
    Kept μ (memory μ prime cover wanted controls bank out len p) out := by
  intro q hq
  unfold memory
  repeat rw [Function.update_of_ne (by omega)]

theorem memory_values (μ : ℕ → ℤ) (prime cover wanted controls bank out len p : ℕ) :
    Seg (memory μ prime cover wanted controls bank out len p) out
      (values prime cover wanted controls bank out len p) := by
  intro i hi
  have hi' : i < 8 := by simpa [values] using hi
  interval_cases i <;> simp [memory,values]

def program : Program := [body]

theorem program_length : program.length=1 := rfl

variable {lim : Limits} {P : Program} {d : ℕ}

theorem meets {pMain prime cover wanted controls bank out len p : ℕ} {μ : ℕ → ℤ}
    (main : P[pMain]?=some body) (hw : (lim.space : ℤ) ≤ lim.word)
    (hprime : prime ≤ out) (hcover : cover ≤ out) (hwanted : wanted ≤ out)
    (hcontrols : controls ≤ out) (hbank : bank ≤ out)
    (hspace : out+8 ≤ lim.space) (hlen : (len : ℤ) ≤ lim.word) (hp : (p : ℤ) ≤ lim.word) :
    Meets lim P pMain d [prime,cover,wanted,controls,bank,out,len,p] μ 600
      (fun r ν => r=(out : ℤ) ∧ Seg ν out (values prime cover wanted controls bank out len p) ∧ Kept μ ν out) := by
  apply Meets.of_body main
  unfold body
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.setToThen (out+8 : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.storeToThen out prime ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.storeToThen (out+1) cover ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.storeToThen (out+2) wanted ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.storeToThen (out+3) controls ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.storeToThen (out+4) bank ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.storeToThen (out+5) (out+8 : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.storeToThen (out+6) len ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.storeToThen (out+7) p ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.setToThen out ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
  exact ⟨rfl,memory_values μ prime cover wanted controls bank out len p,
    memory_kept μ prime cover wanted controls bank out len p⟩

theorem program_meets {prime cover wanted controls bank out len p : ℕ} {μ : ℕ → ℤ}
    (hw : (lim.space : ℤ) ≤ lim.word)
    (hprime : prime ≤ out) (hcover : cover ≤ out) (hwanted : wanted ≤ out)
    (hcontrols : controls ≤ out) (hbank : bank ≤ out)
    (hspace : out+8 ≤ lim.space) (hlen : (len : ℤ) ≤ lim.word) (hp : (p : ℤ) ≤ lim.word) :
    Meets lim program 0 d [prime,cover,wanted,controls,bank,out,len,p] μ 600
      (fun r ν => r=(out : ℤ) ∧ Seg ν out (values prime cover wanted controls bank out len p) ∧ Kept μ ν out) :=
  meets rfl hw hprime hcover hwanted hcontrols hbank hspace hlen hp

end ThreeSum.LightEncodedColorResult
end

section
/-! unit: Submission.ThreeSum.EncodedColorPipelineData (from Submission/Submission/ThreeSum/EncodedColorPipelineData.lean) -/

/-! # One retained selected-color payload, from original input to shared sources -/

namespace ThreeSum.EncodedColorPipelineData

open Light Scales BandScales ColorClassLists EncodedColorNormalizedData

local instance (n : ℕ) : NeZero (radix n) := ⟨Nat.ne_of_gt (radix_pos n)⟩

def coverBase (free n : ℕ) : ℕ :=
  EncodedColorLayout.cover free n (bandSize n) (radix n) (primeWindow n)

def wantedHeader (free n len : ℕ) : ℕ :=
  LightGuardedWanted.wantedFree (coverBase free n) (microHalf (inputBits n)) (blockCount (inputBits n)) len

def controls (free n : ℕ) (A B C : List ℤ)
    (hsA : A.Pairwise (· < ·)) (hsB : B.Pairwise (· < ·)) (hsC : C.Pairwise (· < ·)) : ℕ :=
  LightEncodedColorFiniteSources.base (coverBase free n) n
    (EncodedColorPrimeReadyData.selected n A B C hsA hsB hsC) (radix n) (incidences n A B C hsA hsB hsC)

def bankHeader (free n : ℕ) (A B C : List ℤ)
    (hsA : A.Pairwise (· < ·)) (hsB : B.Pairwise (· < ·)) (hsC : C.Pairwise (· < ·)) : ℕ :=
  LightSourceBandHost.bankHeader (LightSourceControlsHost.sourceBase (controls free n A B C hsA hsB hsC))
    B.length C.length (bandSize n) (microHalf (inputBits n)) (blockCount (inputBits n))

def finish (free n : ℕ) (A B C : List ℤ)
    (hsA : A.Pairwise (· < ·)) (hsB : B.Pairwise (· < ·)) (hsC : C.Pairwise (· < ·)) : ℕ :=
  LightSourceControlsHost.finish (controls free n A B C hsA hsB hsC) B.length C.length (bandSize n)
    (microHalf (inputBits n)) (blockCount (inputBits n)) (mu n)

def values (free n : ℕ) (A B C : List ℤ)
    (hsA : A.Pairwise (· < ·)) (hsB : B.Pairwise (· < ·)) (hsC : C.Pairwise (· < ·)) : List ℤ :=
  LightEncodedColorResult.values (EncodedColorLayout.prime free n (bandSize n)) (coverBase free n)
    (wantedHeader free n (incidences n A B C hsA hsB hsC).length) (controls free n A B C hsA hsB hsC)
    (bankHeader free n A B C hsA hsB hsC) (finish free n A B C hsA hsB hsC)
    (incidences n A B C hsA hsB hsC).length (EncodedColorPrimeReadyData.selected n A B C hsA hsB hsC)

structure Stored (μ : ℕ → ℤ) (free n : ℕ) (color : Coloring.Parameter (inputBits n+1)) (x : Fin n → ℤ)
    (A B C : List ℤ) (hsA : A.Pairwise (· < ·)) (hsB : B.Pairwise (· < ·)) (hsC : C.Pairwise (· < ·)) : Prop where
  heads : Seg μ (finish free n A B C hsA hsB hsC) (values free n A B C hsA hsB hsC)
  normalizedHeads : Seg μ free (EncodedColorLayout.normalizedHeads free n (bandSize n))
  countCell : μ (EncodedColorLayout.normalizedEnd free n (bandSize n))=
    ((incidences n A B C hsA hsB hsC).length : ℤ)
  normalized : SourceFiniteData.Normalized μ
    (EncodedColorLayout.av free n) (EncodedColorLayout.ae free n)
    (EncodedColorLayout.bv free n) (EncodedColorLayout.be free n)
    (EncodedColorLayout.cv free n) (EncodedColorLayout.ce free n)
    (EncodedColorLayout.tables free n) (EncodedColorLayout.rec free n (bandSize n))
    (EncodedColorLayout.vals free n (bandSize n)) (bandSize n) (bandSize_pos n)
    (classList color x 0 1) (classList color x 1 1) (classList color x 2 (-1))
    A B C hsA hsB hsC ((incidences n A B C hsA hsB hsC).length : ℤ)
  primes : EncodedColorPrimeData.Stored μ (EncodedColorLayout.prime free n (bandSize n))
    (radix n) (primeWindow n) (EncodedColorPrimeReadyData.moduli n A B C hsA hsB hsC)
  cover : LightCoverKeyData.Stored μ (coverBase free n) (microHalf (inputBits n)) (blockCount (inputBits n))
  wanted : LightWantedSetup.Output μ (wantedHeader free n (incidences n A B C hsA hsB hsC).length) (radix n)
    (LightGuardedWanted.left (EncodedColorPrimeReadyData.selected n A B C hsA hsB hsC) (incidences n A B C hsA hsB hsC))
    (LightGuardedWanted.right (microHalf (inputBits n)) (blockCount (inputBits n)))
    (3*(incidences n A B C hsA hsB hsC).length)
    (LightGuardedWanted.totalKeys (microHalf (inputBits n)) (blockCount (inputBits n)))
    (RawAKeyLists.selected (radix n) (EncodedColorPrimeReadyData.selected n A B C hsA hsB hsC)
      (incidences n A B C hsA hsB hsC) (microHalf (inputBits n)) (blockCount (inputBits n)))
  sources : SourceFiniteData.Stored μ (controls free n A B C hsA hsB hsC) (bandSize n)
    (EncodedColorPrimeReadyData.selected n A B C hsA hsB hsC)
    (microHalf (inputBits n)) (blockCount (inputBits n)) (mu n) B C
    (RawAKeyLists.selected (radix n) (EncodedColorPrimeReadyData.selected n A B C hsA hsB hsC)
      (incidences n A B C hsA hsB hsC) (microHalf (inputBits n)) (blockCount (inputBits n)) : ℤ)
    (finish free n A B C hsA hsB hsC : ℤ)
  countBound : radix n*(μ (wantedHeader free n (incidences n A B C hsA hsB hsC).length)).toNat ≤
    3*(incidences n A B C hsA hsB hsC).length*
      LightGuardedWanted.totalKeys (microHalf (inputBits n)) (blockCount (inputBits n))
  lifts : Seg μ (LightCoverKeyData.keyEnd (coverBase free n) (microHalf (inputBits n)) (blockCount (inputBits n)))
    (RawAKeyLists.keys (EncodedColorPrimeReadyData.selected n A B C hsA hsB hsC) (incidences n A B C hsA hsB hsC))

def Output (μ : ℕ → ℤ) (free n : ℕ) (color : Coloring.Parameter (inputBits n+1)) (x : Fin n → ℤ) (r : ℤ) : Prop :=
  ∃ (A : List ℤ) (hsA : A.Pairwise (· < ·)) (B : List ℤ) (hsB : B.Pairwise (· < ·))
    (C : List ℤ) (hsC : C.Pairwise (· < ·)),
    r=(finish free n A B C hsA hsB hsC : ℤ) ∧ Stored μ free n color x A B C hsA hsB hsC

theorem ordered (free n : ℕ) (A B C : List ℤ)
    (hsA : A.Pairwise (· < ·)) (hsB : B.Pairwise (· < ·)) (hsC : C.Pairwise (· < ·)) :
    EncodedColorLayout.prime free n (bandSize n)+6 ≤ coverBase free n ∧
    free+8 ≤ coverBase free n ∧ coverBase free n ≤ controls free n A B C hsA hsB hsC ∧
    wantedHeader free n (incidences n A B C hsA hsB hsC).length+4 ≤ controls free n A B C hsA hsB hsC ∧
    controls free n A B C hsA hsB hsC+3 ≤ finish free n A B C hsA hsB hsC ∧
    bankHeader free n A B C hsA hsB hsC+5 ≤ finish free n A B C hsA hsB hsC := by
  have hp := EncodedColorLayout.prime_le_cover free n (bandSize n) (radix n) (primeWindow n)
  have hf := EncodedColorLayout.free_le_prime free n (bandSize n)
  have hc := LightEncodedColorFiniteSources.free_le_base (coverBase free n) n
    (EncodedColorPrimeReadyData.selected n A B C hsA hsB hsC) (radix n) (incidences n A B C hsA hsB hsC)
  have hw := EncodedColorWantedData.header_le_nextFree
    (wantedHeader free n (incidences n A B C hsA hsB hsC).length) (radix n)
    (LightGuardedWanted.left (EncodedColorPrimeReadyData.selected n A B C hsA hsB hsC) (incidences n A B C hsA hsB hsC))
    (LightGuardedWanted.right (microHalf (inputBits n)) (blockCount (inputBits n)))
    (3*(incidences n A B C hsA hsB hsC).length)
    (LightGuardedWanted.totalKeys (microHalf (inputBits n)) (blockCount (inputBits n)))
    (RawAKeyLists.selected (radix n) (EncodedColorPrimeReadyData.selected n A B C hsA hsB hsC)
      (incidences n A B C hsA hsB hsC) (microHalf (inputBits n)) (blockCount (inputBits n)) : ℤ)
  have hs := SourceFiniteData.source_ends (controls free n A B C hsA hsB hsC) B.length C.length
    (bandSize n) (microHalf (inputBits n)) (blockCount (inputBits n)) (mu n)
  change _ ≤ coverBase free n at hp
  change _ ≤ controls free n A B C hsA hsB hsC at hc hw
  change controls free n A B C hsA hsB hsC+3 ≤ finish free n A B C hsA hsB hsC ∧ _ ∧
    bankHeader free n A B C hsA hsB hsC+5 ≤ finish free n A B C hsA hsB hsC at hs
  exact ⟨hp,by omega,hc,hw,hs.1,hs.2.2⟩

end ThreeSum.EncodedColorPipelineData
end

section
/-! unit: Submission.ThreeSum.EncodedColorWantedCosts (from Submission/Submission/ThreeSum/EncodedColorWantedCosts.lean) -/

/-! # Numeric envelopes for the actually balanced wanted records -/

namespace ThreeSum.EncodedColorWantedCosts

open Light WantedResidueKeys

set_option maxHeartbeats 1800000

def time (P M h J U len : ℕ) : ℕ :=
  LightCoverKeys.time h J+LightRawAKeys.time len U+
    LightOriginalOffset.time M (3*len) (LightGuardedWanted.totalKeys h J)
      (LightGuardedWanted.keyBound P h J)+
    2000*(3*len+LightGuardedWanted.totalKeys h J+M+
      3*len*LightGuardedWanted.totalKeys h J/M+1)*
      (Nat.log 2 (LightGuardedWanted.keyBound P h J+1)+Nat.log 2 (M+M+1)+1)+400

def sourceBase (free M h J len : ℕ) : ℕ :=
  LightWantedSetup.pairBase (LightGuardedWanted.wantedFree free h J len)
    (3*len) (LightGuardedWanted.totalKeys h J) M+
    2*(3*len*LightGuardedWanted.totalKeys h J/M)

def space (free P M h J U len : ℕ) : ℕ :=
  max (LightCoverKeys.space free h J)
    (max (LightRawAKeys.space (LightCoverKeyData.keyEnd free h J) len U)
      (max (LightOriginalOffset.space (LightGuardedWanted.wantedFree free h J len)
        M (3*len+LightGuardedWanted.totalKeys h J) (LightGuardedWanted.keyBound P h J))
        (max (LightSourceResidues.space
          (LightWantedSetup.pairBase (LightGuardedWanted.wantedFree free h J len)
            (3*len) (LightGuardedWanted.totalKeys h J) M)
          M (LightGuardedWanted.keyBound P h J) M)
          (sourceBase free M h J len))))

theorem time_le (P M h J U : ℕ) [NeZero M] (xs : List ℤ) :
    LightGuardedWanted.time P M h J U xs ≤ time P M h J U xs.length := by
  have h := LightBalancedWanted.time_bound M (LightGuardedWanted.left P xs)
    (LightGuardedWanted.right h J) (3*xs.length) (LightGuardedWanted.totalKeys h J)
    (LightGuardedWanted.keyBound P h J)
  unfold LightGuardedWanted.time time
  omega

theorem sourceBase_eq (free M h J len : ℕ) :
    sourceBase free M h J len=LightCoverKeyData.keyEnd free h J+
      6*len+2*LightGuardedWanted.totalKeys h J+3*M+5+
      2*(3*len*LightGuardedWanted.totalKeys h J/M) := by
  unfold sourceBase LightWantedSetup.pairBase LightSourceBucketSetup.next LightWantedSetup.bucketBase
    LightWantedSetup.rightCodes LightWantedSetup.leftCodes LightGuardedWanted.wantedFree
  omega

theorem sourceBase_le (free P M h J : ℕ) [NeZero M] (xs : List ℤ) :
    EncodedColorWantedData.nextFree (LightGuardedWanted.wantedFree free h J xs.length) M
      (LightGuardedWanted.left P xs) (LightGuardedWanted.right h J)
      (3*xs.length) (LightGuardedWanted.totalKeys h J) (RawAKeyLists.selected M P xs h J) ≤
        sourceBase free M h J xs.length := by
  have h := LightBalancedWanted.total_le_div M (LightGuardedWanted.left P xs)
    (LightGuardedWanted.right h J) (3*xs.length) (LightGuardedWanted.totalKeys h J)
  rw [LightGuardedWanted.selected_eq] at h
  unfold EncodedColorWantedData.nextFree sourceBase
  exact Nat.add_le_add_left (Nat.mul_le_mul_left 2 h) _

theorem space_le (free P M h J U : ℕ) [NeZero M] (xs : List ℤ) :
    LightGuardedWanted.space free P M h J U xs ≤ space free P M h J U xs.length := by
  have h := sourceBase_le free P M h J xs
  unfold LightGuardedWanted.space LightBalancedWanted.space LightWantedSetup.space space
  rw [LightGuardedWanted.selected_eq]
  exact max_le_max le_rfl (max_le_max le_rfl (max_le_max le_rfl (max_le_max le_rfl h)))

theorem keyBound_mono {P P' h J : ℕ} (hP : P ≤ P') :
    LightGuardedWanted.keyBound P h J ≤ LightGuardedWanted.keyBound P' h J := by
  unfold LightGuardedWanted.keyBound
  omega

theorem sourceBase_mono {free M h J len len' : ℕ} (hlen : len ≤ len') :
    sourceBase free M h J len ≤ sourceBase free M h J len' := by
  rw [sourceBase_eq,sourceBase_eq]
  gcongr

theorem time_mono {P P' M h J U len len' : ℕ} (hP : P ≤ P') (hlen : len ≤ len') :
    time P M h J U len ≤ time P' M h J U len' := by
  have hkey := keyBound_mono (h := h) (J := J) hP
  unfold time LightRawAKeys.time LightOriginalOffset.time LightResidueHistogram.time
    LightResidues.residuesTime LightResidues.residueBudget LightHistogram.histogramTime
    LightHistogram.countTime LightReportingAffine.time
  gcongr

theorem space_mono {free P P' M h J U len len' : ℕ} (hP : P ≤ P') (hlen : len ≤ len') :
    space free P M h J U len ≤ space free P' M h J U len' := by
  have hkey := keyBound_mono (h := h) (J := J) hP
  have hbase := sourceBase_mono (free := free) (M := M) (h := h) (J := J) hlen
  unfold space LightRawAKeys.space LightOriginalOffset.space LightSourceResidues.space
    LightWantedSetup.pairBase LightSourceBucketSetup.next LightWantedSetup.bucketBase
    LightWantedSetup.rightCodes LightWantedSetup.leftCodes LightGuardedWanted.wantedFree
  gcongr

theorem word_mono {P P' M h J U len len' : ℕ} (hP : P ≤ P') (hlen : len ≤ len') :
    LightGuardedWanted.word P M h J U len ≤ LightGuardedWanted.word P' M h J U len' := by
  have hkey := keyBound_mono (h := h) (J := J) hP
  unfold LightGuardedWanted.word LightRawAKeys.word LightBalancedWanted.word
    LightOriginalOffset.word LightKaratsuba.wordBound LightSourceResidues.word
  gcongr

end ThreeSum.EncodedColorWantedCosts
end

section
/-! unit: Submission.ThreeSum.EncodedColorStageCosts (from Submission/Submission/ThreeSum/EncodedColorStageCosts.lean) -/

/-! # Uniform budgets for wanted records followed by the shared source banks -/

namespace ThreeSum.EncodedColorStageCosts

open Scales BandScales ArithmeticStageBounds

def incidenceCap (n : ℕ) : ℕ := bandSize n*ColorBandBounds.count n (bandSize n)

def sourceBase (free n M len : ℕ) : ℕ :=
  EncodedColorWantedCosts.sourceBase free M (microHalf (inputBits n)) (blockCount (inputBits n)) len

def time (n P M U len : ℕ) : ℕ :=
  EncodedColorWantedCosts.time P M (microHalf (inputBits n)) (blockCount (inputBits n)) U len+
    EncodedColorSourcesCosts.time n P U M+400

def space (free n P M U len : ℕ) : ℕ :=
  max (EncodedColorWantedCosts.space free P M (microHalf (inputBits n)) (blockCount (inputBits n)) U len)
    (SourceFiniteCosts.space (sourceBase free n M len) n P U M)

def word (n P M U len : ℕ) : ℕ :=
  LightEncodedColorWantedSources.word n P M U len

def depth (n M len : ℕ) : ℕ := LightEncodedColorWantedSources.depth n M len

theorem source_time_mono {n p P U D : ℕ} (hp : p ≤ P) :
    EncodedColorSourcesCosts.time n p U D ≤ EncodedColorSourcesCosts.time n P U D := by
  unfold EncodedColorSourcesCosts.time SourceFiniteCosts.time
  gcongr

theorem source_space_mono {base bound n p P U D : ℕ} (hb : base ≤ bound) (hp : p ≤ P) :
    SourceFiniteCosts.space base n p U D ≤ SourceFiniteCosts.space bound n P U D := by
  unfold SourceFiniteCosts.space
  gcongr

theorem source_word_mono {n p P U D : ℕ} (hp : p ≤ P) :
    SourceFiniteCosts.word n p U D ≤ SourceFiniteCosts.word n P U D := by
  unfold SourceFiniteCosts.word LightSourceControlsHost.word LightSourceBandHost.word
    LightSourceBandPair.word LightSourceBandStep.word LightSourceResidues.word
  gcongr

theorem base_le {free n p M len : ℕ} [NeZero M] {xs : List ℤ} (hlen : xs.length ≤ len) :
    LightEncodedColorFiniteSources.base free n p M xs ≤ sourceBase free n M len :=
  (EncodedColorWantedCosts.sourceBase_le free p M (microHalf (inputBits n))
    (blockCount (inputBits n)) xs).trans (EncodedColorWantedCosts.sourceBase_mono hlen)

theorem time_le {n p P M U len : ℕ} [NeZero M] {xs : List ℤ}
    (hp : p ≤ P) (hlen : xs.length ≤ len) :
    LightEncodedColorWantedSources.time n p M U xs ≤ time n P M U len := by
  have hw := (EncodedColorWantedCosts.time_le p M (microHalf (inputBits n))
    (blockCount (inputBits n)) U xs).trans (EncodedColorWantedCosts.time_mono hp hlen)
  have hs := source_time_mono (n := n) (U := U) (D := M) hp
  unfold LightEncodedColorWantedSources.time time
  omega

theorem space_le {free n p P M U len : ℕ} [NeZero M] {xs : List ℤ}
    (hp : p ≤ P) (hlen : xs.length ≤ len) :
    LightEncodedColorWantedSources.space free n p M U xs ≤ space free n P M U len := by
  have hw := (EncodedColorWantedCosts.space_le free p M (microHalf (inputBits n))
    (blockCount (inputBits n)) U xs).trans (EncodedColorWantedCosts.space_mono hp hlen)
  exact max_le_max hw (source_space_mono (base_le hlen) hp)

theorem word_le {n p P M U len len' : ℕ} (hp : p ≤ P) (hlen : len ≤ len') :
    LightEncodedColorWantedSources.word n p M U len ≤ word n P M U len' :=
  max_le_max (EncodedColorWantedCosts.word_mono hp hlen) (source_word_mono hp)

theorem depth_le {n M len len' : ℕ} (hlen : len ≤ len') :
    LightEncodedColorWantedSources.depth n M len ≤ depth n M len' := by
  unfold depth LightEncodedColorWantedSources.depth
  omega

theorem finish_le {base bound NL NR n : ℕ} (hn : 0 < n)
    (hb : base ≤ bound) (hNL : NL ≤ n) (hNR : NR ≤ n) :
    LightSourceControlsHost.finish base NL NR (bandSize n)
      (microHalf (inputBits n)) (blockCount (inputBits n)) (mu n) ≤ SourceFiniteCosts.finish bound n := by
  apply (SourceFiniteCosts.finish_le hn hNL hNR).trans
  unfold SourceFiniteCosts.finish
  omega

theorem selected_le_maxMod {n : ℕ} {A B C : List ℤ}
    {hsA : A.Pairwise (· < ·)} {hsB : B.Pairwise (· < ·)} {hsC : C.Pairwise (· < ·)}
    (hR : 4 ≤ radix n) : EncodedColorPrimeReadyData.selected n A B C hsA hsB hsC ≤ maxMod n := by
  have hp := EncodedColorPrimeReadyData.selected_guard (A := A) (B := B) (C := C)
    (hsA := hsA) (hsB := hsB) (hsC := hsC) hR
  have hy := primeWindow_ge_two n
  have hm : radix n ≤ maxMod n := by
    unfold maxMod
    exact Nat.le_mul_of_pos_right _ (by positivity)
  omega

end ThreeSum.EncodedColorStageCosts
end

section
/-! unit: Submission.ThreeSum.LightBandRawAResources (from Submission/Submission/ThreeSum/LightBandRawAResources.lean) -/

/-!
# Exact resource formulas for the original-input band and incidence program

These formulas use the existing selected-color layout without changing any
address or procedure. The physical BC, AB, AC owner records and the packed
value, owner, and sorted-position arrays are all included in the extent.
-/

namespace ThreeSum.LightBandRawAResources

open Light EncodedColorLayout

set_option maxHeartbeats 1800000
set_option maxRecDepth 12000

def cells (W n g : ℕ) : ℕ :=
  LightBandRawAColor.space (tables 0 n) (vals 0 n g) W n g

theorem space_eq (free W n g : ℕ) :
    LightBandRawAColor.space (tables free n) (vals free n g) W n g=free+cells W n g := by
  unfold cells LightBandRawAColor.space LightColorBands.space ColorBandBounds.space
    LightBandRawA.space LightBandRawA.positionBase LightBandRawA.ownerBase LightBandRawA.capacity
    vals rec tables ce cv be bv ae av class2 class1 class0 colors
  omega

theorem cells_eq (W n g : ℕ) : cells W n g=
    max (19+14*n+ColorBandBounds.count n g+ColorBandBounds.width n g+W)
      (17+13*n+5*ColorBandBounds.count n g+3*g*ColorBandBounds.count n g) := by
  unfold cells LightBandRawAColor.space LightColorBands.space ColorBandBounds.space
    LightBandRawA.space LightBandRawA.positionBase LightBandRawA.ownerBase LightBandRawA.capacity
    vals rec tables ce cv be bv ae av class2 class1 class0 colors
  congr 1 <;> ring

theorem clog_le_self (n : ℕ) : Nat.clog 2 n ≤ n :=
  Nat.clog_le_of_le_pow (Nat.le_of_lt Nat.lt_two_pow_self)

theorem count_le (n g : ℕ) : ColorBandBounds.count n g ≤ 3*n^2 :=
  Nat.mul_le_mul_left 3 (Nat.pow_le_pow_left (BandPartition.size_le n g) 2)

theorem width_le (n g : ℕ) : ColorBandBounds.width n g ≤ 3*n+1 := by
  have hm := BandPartition.size_le n g
  have hc := clog_le_self (BandPartition.size n g+BandPartition.size n g+BandPartition.size n g+1)
  unfold ColorBandBounds.width LightBandEnumeration.width
  omega

theorem word_le (W n g U : ℕ) :
    LightBandRawAColor.word W n g U ≤ 2^(W+1)+3*n^2+29*n+2*g+9*U+100 := by
  have hm := BandPartition.size_le n g
  have hq := Nat.pow_le_pow_left hm 2
  unfold LightBandRawAColor.word LightColorBands.word ColorBandBounds.word
    LightBandEnumeration.word LightBandRawACatalog.word LightBandCandidates.word
    LightBandRawA.word LightBandEnumeration.count
  nlinarith only [hm,hq]

theorem depth_le (W n g : ℕ) : LightBandRawAColor.depth W n g ≤ W+5*n+21 := by
  have hc := clog_le_self n
  have hw := width_le n g
  unfold LightBandRawAColor.depth LightColorBands.depth ColorBandBounds.depth
  omega

end ThreeSum.LightBandRawAResources
end

section
/-! unit: Submission.ThreeSum.LightReportingSuffixBoxes (from Submission/Submission/ThreeSum/LightReportingSuffixBoxes.lean) -/

/-! # Actual shrinking-suffix box preprocessing for an original valid block prefix -/

namespace ThreeSum.LightReportingSuffixBoxes

open Light Finset ThreeSum.SubsetAddress ThreeSum.LightPascal
open BlockRows BlockForced BlockEncoding BlockIndexedQuery StoredReporting
open GlobalEncoding LocalCoverBounds LightBlockQuery ReportingHostSuffix

variable {lim : Limits}
variable {β γ : Type*} [Fintype β] [Fintype γ] [DecidableEq β] [DecidableEq γ]

def localLeaf {h J k : ℕ} (hk : k ≤ J) (pMod shift : ℤ) (B : Finset β) (C : Finset γ)
    (b : β → ℤ) (c : γ → ℤ) (q : GlobalOutput h J)
    (pre : List (Finset (Fin (512*h)))) : Finset (Fin (suffixStage J (512*h) k)) → ℤ :=
  leafWeight (block_fit hk) (leftSource pMod B b q) (rightSource pMod shift C c q)
    (suffixStage J (512*h) k) (leftPrefix k (prefixRows (J := J) pre))
    (rightPrefix k (outputRows q) (prefixRows (J := J) pre))

theorem residual_le_suffix {h J k : ℕ} : residualSize h J k ≤ suffixStage J (512*h) k := by
  exact Nat.mul_le_mul_left (J-k) (by omega)

theorem program_meets {μ : ℕ → ℤ} {h J k baseL baseR boxCut boxBase maskBase work depth : ℕ}
    (pMod shift : ℤ) (B : Finset β) (C : Finset γ)
    (b : β → ℤ) (c : γ → ℤ) (q : GlobalOutput h J)
    (pre : List (Finset (Fin (512*h)))) (hk : k ≤ J) (hp : ValidPrefix q k pre)
    (hw : (lim.space : ℤ) ≤ lim.word)
    (hdataL : baseL+(width h J+1)*downsetCap (width h J) (sourceCut h J) ≤ boxBase)
    (hdataR : baseR+(width h J+1)*downsetCap (width h J) (sourceCut h J) ≤ boxBase)
    (hbox : boxBase+(suffixStage J (512*h) k+1)*downsetCap (suffixStage J (512*h) k) boxCut ≤ maskBase)
    (hmasks : maskBase+downsetCap (suffixStage J (512*h) k) boxCut ≤ work)
    (hspace : work+1+tableSize (width h J)+(width h J+1) ≤ lim.space)
    (hword : (((width h J+1)*2^(width h J+1) : ℕ) : ℤ) ≤ lim.word)
    (hvalueWord : ((2^(suffixStage J (512*h) k)*
      ((2^(suffixStage J (512*h) k)*B.card)*(2^(suffixStage J (512*h) k)*C.card)) : ℕ) : ℤ) ≤ lim.word)
    (hboxCut : boxCut ≤ residualSize h J k)
    (hstoredL : LightZetaStages.StoredThrough μ baseL (sourceCut h J)
      (leftSource pMod B b q) (width h J))
    (hstoredR : LightZetaStages.StoredThrough μ baseR (sourceCut h J)
      (rightSource pMod shift C c q) (width h J))
    (hd : depth+width h J+11 ≤ lim.depth) :
    Meets lim LightReportingSuffixSetup.program 29 depth
      [width h J,sourceCut h J,boxCut,suffixStage J (512*h) k,k*h,
        subsetMask (leftPrefix k (prefixRows (J := J) pre)),k*h,
        subsetMask (rightPrefix k (outputRows q) (prefixRows (J := J) pre)),
        suffixStage J (512*h) k,k*(512*h),baseL,baseR,boxBase,maskBase,work]
      μ (LightReportingSuffixSetup.time (width h J) (suffixStage J (512*h) k) boxCut (k*(512*h)))
      (fun _ μ' =>
        LightBoxStages.StoredThrough μ' boxBase boxCut (localLeaf hk pMod shift B C b c q pre)
          (suffixStage J (512*h) k) ∧
        LightZetaStages.StoredThrough μ' baseL (sourceCut h J) (leftSource pMod B b q) (width h J) ∧
        LightZetaStages.StoredThrough μ' baseR (sourceCut h J) (rightSource pMod shift C c q) (width h J) ∧
        KeptBut μ μ' maskBase boxBase
          ((suffixStage J (512*h) k+1)*downsetCap (suffixStage J (512*h) k) boxCut)) := by
  have hQ : ∀ i, (outputRows q i).card = 2*h :=
    fun i => LayerCounts.mem_vertices.mp (q i).2.property
  have hu : ∀ i ∈ prefixIndices J k,
      prefixRows (J := J) pre i ⊆ outputRows q i ∧ (prefixRows (J := J) pre i).card = h := by
    intro i hi
    exact hp.2 i (mem_prefixIndices.mp hi)
  have hLc := leftPrefix_card hk (prefixRows (J := J) pre) (fun i hi => (hu i hi).2)
  have hRc := rightPrefix_card hk (outputRows q) (prefixRows (J := J) pre) hQ hu
  have hQc : (querySet k (outputRows q)).card = residualSize h J k := querySet_card hk _ hQ
  have hpreL : (leftPrefix k (prefixRows (J := J) pre)).card+boxCut ≤ sourceCut h J := by
    have hc := left_union_card_le hk (outputRows q) (prefixRows (J := J) pre) hQ (fun i hi => (hu i hi).2)
    rw [Finset.card_union_of_disjoint (leftPrefix_disjoint_query k _ _),hQc] at hc
    exact (Nat.add_le_add_left hboxCut _).trans hc
  have hpreR : (rightPrefix k (outputRows q) (prefixRows (J := J) pre)).card+boxCut ≤ sourceCut h J := by
    have hc := right_union_card_le hk (outputRows q) (prefixRows (J := J) pre) hQ hu
    rw [Finset.card_union_of_disjoint (rightPrefix_disjoint_query k _ _),hQc] at hc
    exact (Nat.add_le_add_left hboxCut _).trans hc
  have hm := LightReportingSuffixSetup.program_meets (d := depth) (μ := μ)
    (sourceCut := sourceCut h J) (block_fit hk)
    (leftPrefix k (prefixRows (J := J) pre))
    (rightPrefix k (outputRows q) (prefixRows (J := J) pre))
    (leftSource pMod B b q) (rightSource pMod shift C c q)
    hw (sourceCut_le_width h J) (hboxCut.trans residual_le_suffix) (suffixStage_le J (512*h) k)
    hdataL hdataR hbox hmasks hspace hword hvalueWord hpreL hpreR
    (fun S _ => leftSource_abs_le pMod B b q S)
    (fun S _ => rightSource_abs_le pMod shift C c q S) hstoredL hstoredR hd
  rw [hLc,hRc] at hm
  exact hm

end ThreeSum.LightReportingSuffixBoxes
end

section
/-! unit: Submission.ThreeSum.ReportingHostPrefixCatalog (from Submission/Submission/ThreeSum/ReportingHostPrefixCatalog.lean) -/

/-!
# Exact prefix catalog keys and sharing for fixed source occurrences

A catalog key consists only of the first k ordered disjoint balanced row
pairs. Its exact cardinality is (microOutputs*microPartitions)^k. Neither the
remaining output rows nor the wanted A-index enter a local box table once
the global occurrence vector is fixed.
-/

namespace ThreeSum.ReportingHostPrefixCatalog

open Finset LocalGraph LayerCounts BlockRows BlockIndex BlockIndexedQuery
open BlockEncoding BlockForced GlobalEncoding StoredReporting ReportingHostSuffix

set_option linter.unusedSectionVars false

abbrev Prefix (h k : ℕ) := Fin k → Edge (512*h) h

theorem prefix_card (h k : ℕ) :
    Fintype.card (Prefix h k) = ((512*h).choose (2*h)*(2*h).choose h)^k := by
  simp only [Prefix,Fintype.card_fun,Fintype.card_fin,LocalGraph.edge_card]

def leftRows {h J k : ℕ} (p : Prefix h k) : Fin J → Finset (Fin (512*h)) :=
  fun i => if hi : i.val < k then (p ⟨i.val,hi⟩).val.1 else ∅

def rightRows {h J k : ℕ} (p : Prefix h k) : Fin J → Finset (Fin (512*h)) :=
  fun i => if hi : i.val < k then (p ⟨i.val,hi⟩).val.2 else ∅

def leftSet {h J k : ℕ} (p : Prefix h k) : Finset (Fin (J*(512*h))) :=
  leftPrefix k (leftRows p)

def rightSet {h J k : ℕ} (p : Prefix h k) : Finset (Fin (J*(512*h))) :=
  leftPrefix k (rightRows p)

theorem leftSet_card {h J k : ℕ} (hk : k ≤ J) (p : Prefix h k) :
    (leftSet (J := J) p).card = k*h := by
  apply leftPrefix_card hk
  intro i hi
  simp only [leftRows,dif_pos (mem_prefixIndices.mp hi)]
  exact (edge_data _).1

theorem rightSet_card {h J k : ℕ} (hk : k ≤ J) (p : Prefix h k) :
    (rightSet (J := J) p).card = k*h := by
  apply leftPrefix_card hk
  intro i hi
  simp only [rightRows,dif_pos (mem_prefixIndices.mp hi)]
  exact (edge_data _).2.1

def ofValidPrefix {h J k : ℕ} (hk : k ≤ J) (q : GlobalOutput h J)
    (pre : List (Finset (Fin (512*h)))) (hp : ValidPrefix q k pre) : Prefix h k :=
  fun i =>
    let j : Fin J := ⟨i.val,i.isLt.trans_le hk⟩
    ⟨(prefixRows pre j,outputRows q j \ prefixRows pre j),by
      have hu := hp.2 j i.isLt
      have hQ : (outputRows q j).card = 2*h := LayerCounts.mem_vertices.mp (q j).2.property
      apply LayerCounts.mem_edgeSet.mpr
      refine ⟨hu.2,?_,disjoint_sdiff_self_right⟩
      rw [Finset.card_sdiff_of_subset hu.1,hQ,hu.2]
      omega⟩

theorem leftSet_ofValidPrefix {h J k : ℕ} (hk : k ≤ J) (q : GlobalOutput h J)
    (pre : List (Finset (Fin (512*h)))) (hp : ValidPrefix q k pre) :
    leftSet (ofValidPrefix hk q pre hp) = leftPrefix k (prefixRows (J := J) pre) := by
  ext x
  obtain ⟨⟨i,a⟩,rfl⟩ := (coordEquiv J (512*h)).surjective x
  simp only [leftSet,leftPrefix,prefixLeft,mem_indexSet,mem_join,mem_prefixIndices]
  by_cases hi : i.val < k
  · simp only [hi,true_and,leftRows,dif_pos hi,ofValidPrefix]
  · simp only [hi,false_and]

theorem rightSet_ofValidPrefix {h J k : ℕ} (hk : k ≤ J) (q : GlobalOutput h J)
    (pre : List (Finset (Fin (512*h)))) (hp : ValidPrefix q k pre) :
    rightSet (ofValidPrefix hk q pre hp) =
      rightPrefix k (outputRows q) (prefixRows (J := J) pre) := by
  ext x
  obtain ⟨⟨i,a⟩,rfl⟩ := (coordEquiv J (512*h)).surjective x
  simp only [rightSet,leftPrefix,rightPrefix,prefixLeft,prefixRight,mem_indexSet,mem_join,mem_prefixIndices]
  by_cases hi : i.val < k
  · simp only [hi,true_and,rightRows,dif_pos hi,ofValidPrefix]
  · simp only [hi,false_and]

section Sources

variable {β γ : Type*} [Fintype β] [Fintype γ] [DecidableEq β] [DecidableEq γ]

def leftSourceOf {h J : ℕ} (o : Occurrences h J) (P : ℤ) (B : Finset β) (b : β → ℤ) :
    Finset (Fin (J*(512*h))) → ℤ :=
  SubsetTransport.reindex (coordEquiv J (512*h)) (fun S => (leftWeights o P B b S : ℤ))

def rightSourceOf {h J : ℕ} (o : Occurrences h J) (P shift : ℤ) (C : Finset γ) (c : γ → ℤ) :
    Finset (Fin (J*(512*h))) → ℤ :=
  SubsetTransport.reindex (coordEquiv J (512*h)) (fun S => (rightWeights o P shift C c S : ℤ))

theorem leftSource_eq {h J : ℕ} (P : ℤ) (B : Finset β) (b : β → ℤ) (q : GlobalOutput h J) :
    leftSource P B b q = leftSourceOf (outputOccurrences q) P B b := rfl

theorem rightSource_eq {h J : ℕ} (P shift : ℤ) (C : Finset γ) (c : γ → ℤ) (q : GlobalOutput h J) :
    rightSource P shift C c q = rightSourceOf (outputOccurrences q) P shift C c := rfl

theorem leftSource_eq_of_occurrences {h J : ℕ} (P : ℤ) (B : Finset β) (b : β → ℤ)
    {q q' : GlobalOutput h J} (ho : outputOccurrences q = outputOccurrences q') :
    leftSource P B b q = leftSource P B b q' := by rw [leftSource_eq,leftSource_eq,ho]

theorem rightSource_eq_of_occurrences {h J : ℕ} (P shift : ℤ) (C : Finset γ) (c : γ → ℤ)
    {q q' : GlobalOutput h J} (ho : outputOccurrences q = outputOccurrences q') :
    rightSource P shift C c q = rightSource P shift C c q' := by rw [rightSource_eq,rightSource_eq,ho]

def leaf {h J k : ℕ} (hk : k ≤ J) (o : Occurrences h J)
    (P shift : ℤ) (B : Finset β) (C : Finset γ) (b : β → ℤ) (c : γ → ℤ) (p : Prefix h k) :
    Finset (Fin ((J-k)*(512*h))) → ℤ :=
  leafWeight (block_fit hk) (leftSourceOf o P B b) (rightSourceOf o P shift C c)
    (suffixStage J (512*h) k) (leftSet p) (rightSet p)

theorem localLeaf_eq_catalogLeaf {h J k : ℕ} (hk : k ≤ J)
    (P shift : ℤ) (B : Finset β) (C : Finset γ) (b : β → ℤ) (c : γ → ℤ)
    (q : GlobalOutput h J) (pre : List (Finset (Fin (512*h)))) (hp : ValidPrefix q k pre) :
    LightReportingSuffixBoxes.localLeaf hk P shift B C b c q pre =
      leaf hk (outputOccurrences q) P shift B C b c (ofValidPrefix hk q pre hp) := by
  unfold LightReportingSuffixBoxes.localLeaf leaf
  rw [leftSet_ofValidPrefix,rightSet_ofValidPrefix,leftSource_eq,rightSource_eq]
  rfl

theorem localLeaf_shared {h J k : ℕ} (hk : k ≤ J)
    (P shift : ℤ) (B : Finset β) (C : Finset γ) (b : β → ℤ) (c : γ → ℤ)
    {q q' : GlobalOutput h J} {pre pre' : List (Finset (Fin (512*h)))}
    (hp : ValidPrefix q k pre) (hp' : ValidPrefix q' k pre')
    (ho : outputOccurrences q = outputOccurrences q')
    (hkey : ofValidPrefix hk q pre hp = ofValidPrefix hk q' pre' hp') :
    LightReportingSuffixBoxes.localLeaf hk P shift B C b c q pre =
      LightReportingSuffixBoxes.localLeaf hk P shift B C b c q' pre' := by
  rw [localLeaf_eq_catalogLeaf hk P shift B C b c q pre hp,
    localLeaf_eq_catalogLeaf hk P shift B C b c q' pre' hp',ho,hkey]

end Sources

end ThreeSum.ReportingHostPrefixCatalog
end

section
/-! unit: Submission.ThreeSum.ReportingHostPairEnumeration (from Submission/Submission/ThreeSum/ReportingHostPairEnumeration.lean) -/

/-!
# A direct ordered enumeration of every local balanced row pair

First enumerate the h-subsets, then enumerate h-subsets of each complement.
The list contains every edge exactly once and has the exact local catalog
size, without scanning the ambient Boolean cube or all pairs of vertices.
-/

namespace ThreeSum.ReportingHostPairEnumeration

open Finset ThreeSum.SubsetAddress LayerCounts LocalGraph

set_option linter.unusedSimpArgs false

def lefts (L h : ℕ) : List (Finset (Fin L)) := (enumerateLayer L h).map (MaskDecode.decode L)

def rights {L : ℕ} (S : Finset (Fin L)) (h : ℕ) : List (Finset (Fin L)) :=
  QueryCoordinates.missingSets (Finset.univ \ S) h

def pairs (L h : ℕ) : List (Finset (Fin L) × Finset (Fin L)) :=
  (lefts L h).flatMap fun S => (rights S h).map fun R => (S,R)

@[simp] theorem lefts_length (L h : ℕ) : (lefts L h).length = L.choose h := by
  simp [lefts,enumerateLayer_length]

theorem lefts_mem {L h : ℕ} (S : Finset (Fin L)) : S ∈ lefts L h ↔ S.card = h := by
  constructor
  · intro hS
    obtain ⟨m,hm,rfl⟩ := List.mem_map.mp hS
    exact MaskDecode.decode_card_layer hm
  · exact MaskDecode.decoded_layer_complete S

theorem lefts_nodup (L h : ℕ) : (lefts L h).Nodup := by
  apply (enumerateLayer_nodup L h).map_on
  intro a ha b hb he
  have hA := (mem_enumerateLayer L h a).mp ha
  have hB := (mem_enumerateLayer L h b).mp hb
  simpa only [MaskDecode.subsetMask_decode hA.1,MaskDecode.subsetMask_decode hB.1] using
    congrArg subsetMask he

theorem lefts_masks (L h : ℕ) : (lefts L h).map subsetMask = enumerateLayer L h := by
  apply List.ext_getElem
  · simp [lefts]
  · intro i hi hi'
    simp only [List.getElem_map,lefts,List.getElem_map]
    exact MaskDecode.subsetMask_decode ((mem_enumerateLayer L h _).mp (List.getElem_mem hi')).1

@[simp] theorem rights_mem {L h : ℕ} (S R : Finset (Fin L)) :
    R ∈ rights S h ↔ R.card = h ∧ Disjoint S R := by
  rw [rights,QueryCoordinates.missingSets_mem]
  constructor
  · intro h
    refine ⟨h.2,Finset.disjoint_left.mpr ?_⟩
    intro a haS haR
    exact (Finset.mem_sdiff.mp (h.1 haR)).2 haS
  · rintro ⟨hc,hd⟩
    refine ⟨?_,hc⟩
    intro a haR
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ a,fun haS => Finset.disjoint_left.mp hd haS haR⟩

theorem rights_length {L h : ℕ} (S : Finset (Fin L)) (hS : S.card = h) :
    (rights S h).length = (L-h).choose h := by
  simp [rights,Finset.card_sdiff_of_subset (Finset.subset_univ S),hS]

theorem rights_nodup {L : ℕ} (S : Finset (Fin L)) (h : ℕ) : (rights S h).Nodup :=
  QueryCoordinates.missingSets_nodup _ _

theorem pairs_mem {L h : ℕ} (p : Finset (Fin L) × Finset (Fin L)) :
    p ∈ pairs L h ↔ p ∈ edgeSet L h := by
  rw [LayerCounts.mem_edgeSet]
  constructor
  · intro hp
    obtain ⟨S,hS,hp⟩ := List.mem_flatMap.mp hp
    obtain ⟨R,hR,rfl⟩ := List.mem_map.mp hp
    exact ⟨(lefts_mem S).mp hS,(rights_mem S R).mp hR⟩
  · rintro ⟨hS,hR,hd⟩
    exact List.mem_flatMap.mpr ⟨p.1,(lefts_mem p.1).mpr hS,
      List.mem_map.mpr ⟨p.2,(rights_mem p.1 p.2).mpr ⟨hR,hd⟩,rfl⟩⟩

theorem pairs_nodup (L h : ℕ) : (pairs L h).Nodup := by
  apply List.nodup_flatMap.mpr
  constructor
  · intro S _
    exact (rights_nodup S h).map (fun a b he => congrArg Prod.snd he)
  · exact (lefts_nodup L h).imp fun {S T} hST p hp hq => by
      obtain ⟨R,_,rfl⟩ := List.mem_map.mp hp
      obtain ⟨U,_,he⟩ := List.mem_map.mp hq
      exact hST (congrArg Prod.fst he).symm

theorem pairs_length (L h : ℕ) :
    (pairs L h).length = L.choose (2*h)*(2*h).choose h := by
  have hm : ((lefts L h).map (fun S => ((rights S h).map (fun R => (S,R))).length)) =
      List.replicate (lefts L h).length ((L-h).choose h) := by
    apply List.ext_getElem
    · simp
    · intro i hi hi'
      simp only [List.getElem_map,List.length_map,List.getElem_replicate]
      exact rights_length _ ((lefts_mem _).mp (List.getElem_mem (by simpa using hi)))
  calc
    (pairs L h).length = (((lefts L h).map fun S => ((rights S h).map fun R => (S,R)).length)).sum := by
      simp [pairs,List.length_flatMap]
    _ = (lefts L h).length*((L-h).choose h) := by rw [hm]; simp
    _ = L.choose h*(L-h).choose h := by rw [lefts_length]
    _ = L.choose (2*h)*(2*h).choose h := LayerCounts.vertex_degree_identity L h

def leftAt (L h i : ℕ) : Finset (Fin L) := ((lefts L h)[i]?).getD ∅

def rightAt (L h i j : ℕ) : Finset (Fin L) := ((rights (leftAt L h i) h)[j]?).getD ∅

theorem leftAt_eq_get {L h i : ℕ} (hi : i < L.choose h) :
    leftAt L h i = (lefts L h)[i]'(by simpa using hi) := by
  simp [leftAt,List.getElem?_eq_getElem,hi]

theorem leftAt_card {L h i : ℕ} (hi : i < L.choose h) : (leftAt L h i).card = h := by
  rw [leftAt_eq_get hi]
  exact (lefts_mem _).mp (List.getElem_mem _)

theorem rightAt_eq_get {L h i j : ℕ} (hi : i < L.choose h) (hj : j < (L-h).choose h) :
    rightAt L h i j = (rights (leftAt L h i) h)[j]'(by rw [rights_length _ (leftAt_card hi)]; exact hj) := by
  have hlen : j < (rights (leftAt L h i) h).length := by rw [rights_length _ (leftAt_card hi)]; exact hj
  simp [rightAt,List.getElem?_eq_getElem hlen]

theorem pairAt_mem {L h i j : ℕ} (hi : i < L.choose h) (hj : j < (L-h).choose h) :
    (leftAt L h i,rightAt L h i j) ∈ edgeSet L h := by
  rw [LayerCounts.mem_edgeSet]
  refine ⟨leftAt_card hi,?_⟩
  rw [rightAt_eq_get hi hj]
  exact (rights_mem _ _).mp (List.getElem_mem _)

theorem subsetMask_univ_succ (L : ℕ) : subsetMask (Finset.univ : Finset (Fin L))+1 = 2^L := by
  rw [MaskDifference.subsetMask_sum,Fin.sum_univ_eq_sum_range]
  induction L with
  | zero => simp
  | succ L ih =>
      rw [Finset.sum_range_succ,Nat.pow_succ]
      omega

theorem leftAt_mask {L h i : ℕ} (hi : i < L.choose h) :
    subsetMask (leftAt L h i) = (enumerateLayer L h)[i]'(by rw [enumerateLayer_length]; exact hi) := by
  have hiL : i < (lefts L h).length := by rw [lefts_length]; exact hi
  have hiE : i < (enumerateLayer L h).length := by rw [enumerateLayer_length]; exact hi
  have he := congrArg (fun xs : List ℕ => xs[i]?.getD 0) (lefts_masks L h)
  rw [leftAt_eq_get hi]
  simpa only [List.getElem?_map,List.getElem?_eq_getElem hiL,
    List.getElem?_eq_getElem hiE,Option.map_some,Option.getD_some] using he

end ThreeSum.ReportingHostPairEnumeration
end

section
/-! unit: Submission.ThreeSum.LightReportingPairRows (from Submission/Submission/ThreeSum/LightReportingPairRows.lean) -/

/-!
# Actual direct construction of all local balanced row pairs

An own-power layer enumerator constructs the left subsets. For each left
subset, an actual output-sensitive query enumerator constructs its disjoint
right subsets, and an affine pass writes the matching repeated left mask.
-/

namespace ThreeSum.LightReportingPairRows

open Light ThreeSum.SubsetAddress ThreeSum.LightPascal ThreeSum.LightSubsetAddress
open ReportingHostPairEnumeration

set_option maxHeartbeats 1800000

variable {lim : Limits}

def roundBody (pQuery pAffine : ℕ) : Stmt :=
  (Stmt.seq (
  .set 10 (M ((Expr.op Op.add (v 2 ) ( v 9)))) ) (Stmt.seq (
  .set 11 ((Expr.op Op.sub (v 7 ) ( v 10))) ) (Stmt.seq (
  .call pQuery [v 0,v 11,v 1,(Expr.op Op.add (v 4 ) ( v 8)),v 5] 12 ) (Stmt.seq (
  .call pAffine [(Expr.op Op.add (v 4 ) ( v 8)),(Expr.op Op.add (v 3 ) ( v 8)),v 12,v 10,k 0] 13 ) (
  .set 8 ((Expr.op Op.add (v 8 ) ( v 12)))
)))))

def body (pLayer pQuery pAffine : ℕ) : Stmt :=
  (Stmt.seq (
  .call pLayer [v 0,v 1,v 2,v 5] 6 ) (Stmt.seq (
  .set 7 ((Expr.op Op.sub (M ((Expr.op Op.add (v 5 ) ( v 0))) ) ( k 1))) ) (Stmt.seq (
  .set 8 (k 0) ) (Stmt.seq (
  .for 9 (v 6) (roundBody pQuery pAffine) ) (
  .set 0 (v 8)
)))))

def program : Program := LightQueryEnumeration.program ++
  [LightSubsetEnumerationSetup.body 2 4,LightReportingAffine.body,body 5 0 6]

def roundTime (L h : ℕ) : ℕ :=
  LightQueryEnumeration.time L (L-h) h+LightReportingAffine.time ((L-h).choose h)+220

def time (L h : ℕ) : ℕ :=
  LightSubsetEnumerationSetup.time L h+L.choose h*(roundTime L h+20)+130

def Inv (μ : ℕ → ℤ) (L h srcS dstL dstR work j : ℕ) (σ : State) : Prop :=
  ∃ (a b nr r : ℤ) (μ' : ℕ → ℤ),
    σ = ⟨frame [L,h,srcS,dstL,dstR,work,L.choose h,subsetMask (Finset.univ : Finset (Fin L)),
      j*(L-h).choose h,j,a,b,nr,r],μ'⟩ ∧
    SegN μ' srcS (enumerateLayer L h) ∧
    (∀ i < j, ∀ l < (L-h).choose h,
      μ' (dstL+i*(L-h).choose h+l) = (subsetMask (leftAt L h i) : ℤ) ∧
      μ' (dstR+i*(L-h).choose h+l) = (subsetMask (rightAt L h i l) : ℤ)) ∧
    Kept μ μ' srcS

theorem program_meets {μ : ℕ → ℤ} {L h srcS dstL dstR work d : ℕ}
    (hw : (lim.space : ℤ) ≤ lim.word) (hh : 2*h ≤ L)
    (hS : srcS+L.choose h ≤ dstL)
    (hL : dstL+L.choose h*(L-h).choose h ≤ dstR)
    (hR : dstR+L.choose h*(L-h).choose h ≤ work)
    (hspace : work+2*L+2 ≤ lim.space)
    (hword : ((2^(L+1) : ℕ) : ℤ) ≤ lim.word)
    (hd : d+L+3 ≤ lim.depth) :
    Meets lim program 7 d [L,h,srcS,dstL,dstR,work] μ (time L h)
      (fun r μ' => r = (L.choose (2*h)*(2*h).choose h : ℤ) ∧
        SegN μ' srcS (enumerateLayer L h) ∧
        (∀ i < L.choose h, ∀ j < (L-h).choose h,
          μ' (dstL+i*(L-h).choose h+j) = (subsetMask (leftAt L h i) : ℤ) ∧
          μ' (dstR+i*(L-h).choose h+j) = (subsetMask (rightAt L h i j) : ℤ)) ∧
        Kept μ μ' srcS) := by
  have hdeg : 0 < (L-h).choose h := Nat.choose_pos (by omega)
  have hverts : 0 < L.choose h := Nat.choose_pos (by omega)
  have hmask (S : Finset (Fin L)) : (subsetMask S : ℤ) ≤ lim.word := by
    have hb : subsetMask S ≤ 2^(L+1) := (Nat.le_of_lt (subsetMask_isMask S).1).trans
      (Nat.pow_le_pow_right (by decide) (by omega))
    exact (Int.ofNat_le.mpr hb).trans hword
  have hfullWord := hmask (Finset.univ : Finset (Fin L))
  apply Meets.of_body (p := 7) (by rfl : program[7]? = some (body 5 0 6))
  unfold body time
  have hs := LightSubsetEnumerationSetup.meets (P := program) (pMain := 5) (pPowers := 2)
    (pEnum := 4) (d := d+1) (μ := μ) (L := L) (k := h) (dst := srcS) (work := work)
    rfl rfl rfl hw (by omega) hword (by omega) (by omega) (by omega)
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      first
        | refine Ends.callToThen (hs _ (by omega)) ?_ ?_ ?_ ?_
        | refine Ends.callToThen hs ?_ ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, LightSubsetEnumerationSetup.time, roundTime, ]; first | omega | (ring_nf; omega)) | omega | (simp [LightSubsetEnumerationSetup.time, roundTime] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => omega
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, LightSubsetEnumerationSetup.time, roundTime] <;> omega)
      on_goal -1 => (rintro len μ₁ ⟨hlen,hlefts,hpowers,hkeepLayer⟩; try with_unfolding_none refine Ends.skip ?_))
  subst len
  have hpow := hpowers L le_rfl
  have hpowNat : μ₁ (work+L) = ((2^L : ℕ) : ℤ) := by simpa using hpow
  have hfull : ((2^L : ℕ) : ℤ)-1 = (subsetMask (Finset.univ : Finset (Fin L)) : ℤ) := by
    have he : (subsetMask (Finset.univ : Finset (Fin L)) : ℤ)+1 = ((2^L : ℕ) : ℤ) := by
      exact_mod_cast subsetMask_univ_succ L
    omega
  have hfullInt : (2 : ℤ)^L-1 = (subsetMask (Finset.univ : Finset (Fin L)) : ℤ) := by simpa using hfull
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.setToThen (subsetMask (Finset.univ : Finset (Fin L)) : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hpow, hpowNat, hfull, hfullInt, LightSubsetEnumerationSetup.time, roundTime, ]; first | omega | (ring_nf; omega)) | omega | (simp [hpow, hpowNat, hfull, hfullInt, LightSubsetEnumerationSetup.time, roundTime] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, hpow, hpowNat, hfull, hfullInt, LightSubsetEnumerationSetup.time, roundTime] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.setToThen (0 : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, LightSubsetEnumerationSetup.time, roundTime, ]; first | omega | (ring_nf; omega)) | omega | (simp [LightSubsetEnumerationSetup.time, roundTime] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, LightSubsetEnumerationSetup.time, roundTime] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
  refine Ends.pieceThen (Ends.for (lim := lim) (P := program) (d := d) (i := 9) (hi := v 6)
    (body := roundBody 0 6) (T := L.choose h*(roundTime L h+20)+70)
    (Q := Inv μ L h srcS dstL dstR work (L.choose h))
    (Inv μ L h srcS dstL dstR work) (L.choose h) (roundTime L h)
    ?start ?round ?done ?bound (hT := by (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, roundTime, ]; first | omega | (ring_nf; omega)) | omega | (simp [roundTime] <;> first | omega | (ring_nf; omega))))) ?after
  case start =>
    refine ⟨0,0,0,0,μ₁,?_,hlefts,?_,?_⟩
    · simp [update_frame_setLocal]
      change frame [(L : ℤ),h,srcS,dstL,dstR,work,L.choose h,
        subsetMask (Finset.univ : Finset (Fin L)),0,0] =
        frame ([(L : ℤ),h,srcS,dstL,dstR,work,L.choose h,
          subsetMask (Finset.univ : Finset (Fin L)),0,0] ++ [0,0,0,0])
      exact (frame_append_zeros _ 4).symm
    · intro i hi; omega
    · intro i hi
      exact hkeepLayer i ⟨by omega,Or.inl hi⟩
  case round =>
    rintro j _ hj _ ⟨a,b,nr,r,μ',rfl,hlefts,hout,hkeep⟩
    have hjD : j*(L-h).choose h+(L-h).choose h ≤ L.choose h*(L-h).choose h := by
      have hm := Nat.mul_le_mul_right ((L-h).choose h) (show j+1 ≤ L.choose h by omega)
      nlinarith
    have hleftCard := leftAt_card hj
    have hcomp : (Finset.univ \ leftAt L h j).card = L-h := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _),Finset.card_univ,Fintype.card_fin,hleftCard]
    have hread : μ' (srcS+j) = (subsetMask (leftAt L h j) : ℤ) := by
      have hget := hlefts j (by simpa only [List.length_map,enumerateLayer_length] using hj)
      simpa only [List.getElem_map,leftAt_mask hj] using hget
    have hlword := hmask (leftAt L h j)
    have hcword := hmask (Finset.univ \ leftAt L h j)
    have hdiff := MaskDifference.subsetMask_sdiff_int Finset.univ (leftAt L h j) (Finset.subset_univ _)
    unfold roundBody
    (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.setToThen (subsetMask (leftAt L h j) : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hread, roundTime, ]; first | omega | (ring_nf; omega)) | omega | (simp [hread, roundTime] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, hread, roundTime] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
    (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.setToThen (subsetMask (Finset.univ \ leftAt L h j) : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hdiff, roundTime, ]; first | omega | (ring_nf; omega)) | omega | (simp [hdiff, roundTime] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, hdiff, roundTime] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
    have hq := LightQueryEnumeration.meets (P := program) (pMain := 0) (pWeights := 1)
      (pPowers := 2) (pErase := 3) (pEnum := 4) (d := d+1) (μ := μ')
      (dst := dstR+j*(L-h).choose h) (work := work) (t := h)
      rfl rfl rfl rfl rfl (Finset.univ \ leftAt L h j) hw (by omega) hword
      (by rw [hcomp]; omega) (by rw [hcomp]; omega) (by omega)
    rw [hcomp] at hq
    (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      first
        | refine Ends.callToThen (hq _ (by omega)) ?_ ?_ ?_ ?_
        | refine Ends.callToThen hq ?_ ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, roundTime, ]; first | omega | (ring_nf; omega)) | omega | (simp [roundTime] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => omega
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, roundTime] <;> omega)
      on_goal -1 => (rintro count ν ⟨hcount,hnewR,hweights,hkeepQuery⟩; try with_unfolding_none refine Ends.skip ?_))
    have ha := LightReportingAffine.meets (P := program) (p := 6) (d := d+1)
      (μ := ν) (src := dstR+j*(L-h).choose h) (dst := dstL+j*(L-h).choose h)
      (n := (L-h).choose h) (b := (subsetMask (leftAt L h j) : ℤ)) (c := 0)
      rfl hw (by omega) (by omega) (Or.inr (by omega))
      (by intro i hi; simp only [zero_mul,abs_zero]; omega)
      (by intro i hi; simpa only [zero_mul,add_zero,Int.abs_natCast] using hlword)
    (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      first
        | refine Ends.callToThen (ha _ (by omega)) ?_ ?_ ?_ ?_
        | refine Ends.callToThen ha ?_ ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hcount, roundTime, ]; first | omega | (ring_nf; omega)) | omega | (simp [hcount, roundTime] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => omega
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, hcount, roundTime] <;> omega)
      on_goal -1 => (rintro affineRet ξ ⟨hnewL,hkeepAffine⟩; try with_unfolding_none refine Ends.skip ?_))
    (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.setToThen ((j+1)*(L-h).choose h : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hcount, Nat.add_mul, roundTime, ]; first | omega | (ring_nf; omega)) | omega | (simp [hcount, Nat.add_mul, roundTime] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, hcount, Nat.add_mul, roundTime] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
    refine ⟨by simp,(subsetMask (leftAt L h j) : ℤ),
      (subsetMask (Finset.univ \ leftAt L h j) : ℤ),count,affineRet,ξ,?_,?_,?_,?_⟩
    · simp [update_frame_setLocal]
    · intro i hi
      rw [hkeepAffine (srcS+i) (Or.inl (by simp only [List.length_map,enumerateLayer_length] at hi; omega)),
        hkeepQuery (srcS+i) ⟨by simp only [List.length_map,enumerateLayer_length] at hi; omega,
          Or.inl (by simp only [List.length_map,enumerateLayer_length] at hi; omega)⟩]
      exact hlefts i hi
    · intro i hi l hl
      by_cases he : i = j
      · subst i
        constructor
        · simpa only [zero_mul,add_zero,Nat.add_assoc] using hnewL l hl
        · rw [hkeepAffine _ (Or.inr (by omega))]
          have hlen : l < (rights (leftAt L h j) h).length := by rw [rights_length _ hleftCard]; exact hl
          have hr := hnewR l (by simpa only [List.length_map,rights] using hlen)
          simpa only [List.getElem_map,Nat.add_assoc,rights,rightAt_eq_get hj hl] using hr
      · have hij : i < j := by omega
        have hm := Nat.mul_le_mul_right ((L-h).choose h) (show i+1 ≤ j by omega)
        obtain ⟨hprevL,hprevR⟩ := hout i hij l hl
        constructor
        · rw [hkeepAffine _ (Or.inl (by nlinarith)),hkeepQuery _ ⟨by nlinarith,Or.inl (by nlinarith)⟩]
          exact hprevL
        · rw [hkeepAffine _ (Or.inr (by omega)),hkeepQuery _ ⟨by nlinarith,Or.inl (by nlinarith)⟩]
          exact hprevR
    · intro i hi
      exact (hkeepAffine i (Or.inl (by omega))).trans
        ((hkeepQuery i ⟨by omega,Or.inl (by omega)⟩).trans (hkeep i hi))
  case done =>
    intro σ _ hσ
    exact hσ
  case bound =>
    rintro j _ hj _ ⟨a,b,nr,r,μ',rfl,_,_,_⟩
    ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
  case after =>
    rintro _ ⟨a,b,nr,r,μ',rfl,hlefts,hout,hkeep⟩
    (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.setToThen (L.choose h*(L-h).choose h : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, roundTime, ]; first | omega | (ring_nf; omega)) | omega | (simp [roundTime] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, roundTime] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
    refine ⟨?_,hlefts,hout,hkeep⟩
    simp only [LayerCounts.vertex_degree_identity]
    rfl

theorem time_bound {L h : ℕ} (hh : 2*h ≤ L) :
    time L h ≤ 4000*(L+1)^2*(L.choose (2*h)*(2*h).choose h+1) := by
  have hdeg : 0 < (L-h).choose h := Nat.choose_pos (by omega)
  have hs := LightSubsetEnumerationSetup.time_bound L h
  have hq := LightQueryEnumeration.time_bound (t := h) (Nat.sub_le L h)
  have hlinear : L+1 ≤ (L+1)^2 := by nlinarith
  have hv : L.choose h ≤ L.choose h*(L-h).choose h := Nat.le_mul_of_pos_right _ hdeg
  have hm := Nat.mul_le_mul_left (L.choose h) hq
  rw [← LayerCounts.vertex_degree_identity]
  unfold time roundTime LightReportingAffine.time
  nlinarith

end ThreeSum.LightReportingPairRows
end


