-- Prove2me | Definitions.hex_9b.hex_20.Def_WSubmissionThreeSumLightEncodedColorSources
-- name    : WSubmissionThreeSumLightEncodedColorSources
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-14T17:55:55.056868+00:00
-- url     : https://prove2.me/theorems/9b207a64-2a6f-5e24-aaa7-8fdb2cd0bac4
-- title:
--   W module Submission.ThreeSum.LightEncodedColorSources
-- statement:
--   Deterministic integer 3SUM in O(n^1.9202794081847461) word-RAM time: a single word-RAM program decides 3SUM on every instance, and for every kappa its running time is O(n^r) with r = 19202794081847461/10^16 on inputs of polynomial magnitude, for all sufficiently large word sizes. The internal threshold is 1920279408184742288378697551909589122/10^36, strictly below the stated rational. mvp593/math 3sum.
-- source:
--   mvp593/math 3sum/publish (Apache-2.0; Wang Jiong-han weighted cache, c0ldzy17/floration ternary construction, Wharton/Bojnal; benchmark Alman-Vassilevska Williams via Anthropic). Lean v4.33.1 native. Internal exponent 1920279408184742288378697551909589122/10^36; mission specialization at 19202794081847461/10^16 by norm_num.

import Definitions.hex_0d.hex_a2.Def_WSubmissionThreeSumEncodedColorWantedData
import Definitions.hex_86.hex_e8.Def_WSubmissionThreeSumEncodedColorCoverData
import Definitions.hex_06.hex_98.Def_WSubmissionThreeSumLightSourceFinitePrepared
import Definitions.hex_6a.hex_7b.Def_WSubmissionThreeSumApspLangRegions
import Definitions.hex_ba.hex_ac.Def_WSubmissionThreeSumApspLangTactics
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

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
  .set 11 (M (v 9 +' k 2)) ;;
  .set 12 (v 9 +' k 3) ;;
  .set 13 (M (v 10 +' k 6)) ;;
  .call pPower [v 13,v 1] 14 ;;
  .set 15 (M (v 10 +' k 8)) ;;
  .set 16 (M (v 10 +' k 7)) ;;
  .set 17 (M (v 10 +' k 10)) ;;
  .set 18 (M (v 10 +' k 12)) ;;
  .set 19 (M (v 10 +' k 13)) ;;
  .set 20 (M (v 10 +' k 14)) ;;
  .set 21 (M (v 10 +' k 15)) ;;
  .call pSource [v 1,v 15,v 0,v 13,v 16,v 2,v 14,v 18,v 19,v 20,v 21,
    v 3,v 4,v 5,v 6,v 7,v 8,v 12,v 11,v 17] 0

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
    (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
    refine Ends.setToThen (base : ℕ) ?_ ?_ ?_
    on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, readBaseRuntime] <;> first | omega | (ring_nf; omega)) | omega | (simp [readBaseRuntime] <;> first | omega | (ring_nf; omega)))
    on_goal -1 => (focus
                    try have := Std.space_le (by assumption)
                    try have := Std.const_le (by assumption)
                    simp [Limits.Addr, abs_le, -abs_mul, readBaseRuntime] <;> omega)
    try with_unfolding_none refine Ends.skip ?_)
  (focus
    (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
    refine Ends.setToThen (out+3 : ℕ) ?_ ?_ ?_
    on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] <;> first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega)))
    on_goal -1 => (focus
                    try have := Std.space_le (by assumption)
                    try have := Std.const_le (by assumption)
                    simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
    try with_unfolding_none refine Ends.skip ?_)
  (focus
    (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
    refine Ends.setToThen (localPrime h : ℕ) ?_ ?_ ?_
    on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, rLP,addFree6] <;> first | omega | (ring_nf; omega)) | omega | (simp [rLP,addFree6] <;> first | omega | (ring_nf; omega)))
    on_goal -1 => (focus
                    try have := Std.space_le (by assumption)
                    try have := Std.const_le (by assumption)
                    simp [Limits.Addr, abs_le, -abs_mul, rLP,addFree6] <;> omega)
    try with_unfolding_none refine Ends.skip ?_)
  (focus
    (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
    first | refine Ends.callToThen (LightNatPower.meets (d := d+1) (by rfl : program[74]?=some LightNatPower.body) μ hJ hpower _ (by omega)) ?_ ?_ ?_ ?_ | refine Ends.callToThen (LightNatPower.meets (d := d+1) (by rfl : program[74]?=some LightNatPower.body) μ hJ hpower) ?_ ?_ ?_ ?_
    on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] <;> first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega)))
    on_goal -1 => omega
    on_goal -1 => (focus
                    try have := Std.space_le (by assumption)
                    try have := Std.const_le (by assumption)
                    simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
    on_goal -1 => (rintro rMod ν₀ ⟨hrMod,hmem⟩ <;> try with_unfolding_none refine Ends.skip ?_))
  subst ν₀
  have hrMod' : rMod=(modulus h J : ℤ) := hrMod
  (focus
    (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
    refine Ends.setToThen (512*h : ℕ) ?_ ?_ ?_
    on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, rL,addFree8] <;> first | omega | (ring_nf; omega)) | omega | (simp [rL,addFree8] <;> first | omega | (ring_nf; omega)))
    on_goal -1 => (focus
                    try have := Std.space_le (by assumption)
                    try have := Std.const_le (by assumption)
                    simp [Limits.Addr, abs_le, -abs_mul, rL,addFree8] <;> omega)
    try with_unfolding_none refine Ends.skip ?_)
  (focus
    (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
    refine Ends.setToThen (localBucketCap h : ℕ) ?_ ?_ ?_
    on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, rCap,addFree7] <;> first | omega | (ring_nf; omega)) | omega | (simp [rCap,addFree7] <;> first | omega | (ring_nf; omega)))
    on_goal -1 => (focus
                    try have := Std.space_le (by assumption)
                    try have := Std.const_le (by assumption)
                    simp [Limits.Addr, abs_le, -abs_mul, rCap,addFree7] <;> omega)
    try with_unfolding_none refine Ends.skip ?_)
  (focus
    (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
    refine Ends.setToThen (scheduleSize h : ℕ) ?_ ?_ ?_
    on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, rT,addFree10] <;> first | omega | (ring_nf; omega)) | omega | (simp [rT,addFree10] <;> first | omega | (ring_nf; omega)))
    on_goal -1 => (focus
                    try have := Std.space_le (by assumption)
                    try have := Std.const_le (by assumption)
                    simp [Limits.Addr, abs_le, -abs_mul, rT,addFree10] <;> omega)
    try with_unfolding_none refine Ends.skip ?_)
  (focus
    (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
    refine Ends.setToThen (maps free h : ℕ) ?_ ?_ ?_
    on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, rMaps,addFree12] <;> first | omega | (ring_nf; omega)) | omega | (simp [rMaps,addFree12] <;> first | omega | (ring_nf; omega)))
    on_goal -1 => (focus
                    try have := Std.space_le (by assumption)
                    try have := Std.const_le (by assumption)
                    simp [Limits.Addr, abs_le, -abs_mul, rMaps,addFree12] <;> omega)
    try with_unfolding_none refine Ends.skip ?_)
  (focus
    (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
    refine Ends.setToThen (candidates free h : ℕ) ?_ ?_ ?_
    on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, rCandidates,addFree13] <;> first | omega | (ring_nf; omega)) | omega | (simp [rCandidates,addFree13] <;> first | omega | (ring_nf; omega)))
    on_goal -1 => (focus
                    try have := Std.space_le (by assumption)
                    try have := Std.const_le (by assumption)
                    simp [Limits.Addr, abs_le, -abs_mul, rCandidates,addFree13] <;> omega)
    try with_unfolding_none refine Ends.skip ?_)
  (focus
    (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
    refine Ends.setToThen (leftCounts free h : ℕ) ?_ ?_ ?_
    on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, rLeft,addFree14] <;> first | omega | (ring_nf; omega)) | omega | (simp [rLeft,addFree14] <;> first | omega | (ring_nf; omega)))
    on_goal -1 => (focus
                    try have := Std.space_le (by assumption)
                    try have := Std.const_le (by assumption)
                    simp [Limits.Addr, abs_le, -abs_mul, rLeft,addFree14] <;> omega)
    try with_unfolding_none refine Ends.skip ?_)
  (focus
    (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
    refine Ends.setToThen (rightCounts free h : ℕ) ?_ ?_ ?_
    on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, rRight,addFree15] <;> first | omega | (ring_nf; omega)) | omega | (simp [rRight,addFree15] <;> first | omega | (ring_nf; omega)))
    on_goal -1 => (focus
                    try have := Std.space_le (by assumption)
                    try have := Std.const_le (by assumption)
                    simp [Limits.Addr, abs_le, -abs_mul, rRight,addFree15] <;> omega)
    try with_unfolding_none refine Ends.skip ?_)
  have hSource := (LightSourceFinitePrepared.meets LightSourceControlsHostProgram.programProcs
    (d := d+1) (μ := μ) (free := free) (base := base) (p := p) (h := h) (J := J) (cut := cut) (U := U) (M := M)
    (xs := xs) hw (by omega) hp hcut (by omega) (by omega) (by omega) (by omega)
    (by change out+3 < base; omega) hspace hword hB hC hboundB hboundC hcover hwanted).append [body 74 79]
  (focus
    (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
    first | refine Ends.callToThen (hSource _ (by omega)) ?_ ?_ ?_ ?_ | refine Ends.callToThen (hSource) ?_ ?_ ?_ ?_
    on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, LightSourceFinitePrepared.args,hrMod'] <;> first | omega | (ring_nf; omega)) | omega | (simp [LightSourceFinitePrepared.args,hrMod'] <;> first | omega | (ring_nf; omega)))
    on_goal -1 => omega
    on_goal -1 => (focus
                    try have := Std.space_le (by assumption)
                    try have := Std.const_le (by assumption)
                    simp [Limits.Addr, abs_le, -abs_mul, LightSourceFinitePrepared.args,hrMod'] <;> omega)
    on_goal -1 => (rintro r ν ⟨sources,cover,kept⟩ <;> try with_unfolding_none refine Ends.skip ?_))
  exact ⟨sources,cover,EncodedColorWantedData.of_kept hwanted kept le_rfl,kept⟩

end ThreeSum.LightEncodedColorSources
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/


