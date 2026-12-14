-- Prove2me | Definitions.hex_a8.hex_be.Def_WSubmissionThreeSumLightSourceBandBanks
-- name    : WSubmissionThreeSumLightSourceBandBanks
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-14T17:32:26.021642+00:00
-- url     : https://prove2.me/theorems/a8be1f7e-7765-574d-8cf5-c8d6ea0e3d9a
-- title:
--   W module Submission.ThreeSum.LightSourceBandBanks
-- statement:
--   Deterministic integer 3SUM in O(n^1.9202794081847461) word-RAM time: a single word-RAM program decides 3SUM on every instance, and for every kappa its running time is O(n^r) with r = 19202794081847461/10^16 on inputs of polynomial magnitude, for all sufficiently large word sizes. The internal threshold is 1920279408184742288378697551909589122/10^36, strictly below the stated rational. mvp593/math 3sum.
-- source:
--   mvp593/math 3sum/publish (Apache-2.0; Wang Jiong-han weighted cache, c0ldzy17/floration ternary construction, Wharton/Bojnal; benchmark Alman-Vassilevska Williams via Anthropic). Lean v4.33.1 native. Internal exponent 1920279408184742288378697551909589122/10^36; mission specialization at 19202794081847461/10^16 by norm_num.

import Definitions.hex_eb.hex_c4.Def_WSubmissionThreeSumLightSourceBandBankBatch
import Definitions.hex_f1.hex_d3.Def_WSubmissionThreeSumSourceBandBankData
import Definitions.hex_c5.hex_eb.Def_WSubmissionThreeSumLightSourceOccurrenceArray
import Definitions.hex_6a.hex_7b.Def_WSubmissionThreeSumApspLangRegions
import Definitions.hex_ba.hex_ac.Def_WSubmissionThreeSumApspLangTactics
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

/-!
# One occurrence catalog reused across all original source bands

The physical B/C band counts determine the loop length. A single radix
decoder loop constructs the occurrence rows. The bank loop then selects
retained histograms and builds exactly two families per common band and
occurrence. The result header stores the first bank base, band count, band
stride, next free address, and occurrence-row pointer.
-/

namespace ThreeSum.LightSourceBandBanks

open Light GlobalEncoding BlockEncoding BlockCoefficientRows BlockSourceEncoding
open LocalCoverBounds SubsetAddress BlockSourceOccurrenceOrder SourceBandBankLayout SourceBandBankData

set_option maxHeartbeats 4000000
set_option maxRecDepth 18000

def afterCountBody (pRows pBanks : ℕ) : Stmt :=
  .set 19 (v 13 +' k 5) ;;
  .set 20 (v 19 +' v 18 *' v 17) ;;
  .call pRows [v 15,v 0,v 16,v 7,v 20] 21 ;;
  .store (v 13) (v 19) ;;
  .store (v 13 +' k 1) (v 18) ;;
  .store (v 13 +' k 2) (v 17) ;;
  .store (v 13 +' k 3) (v 20) ;;
  .store (v 13 +' k 4) (v 7) ;;
  .call pBanks [v 0,v 1,v 2,v 3,v 4,v 5,v 6,v 7,v 8,v 9,v 10,v 11,v 12,
    v 19,v 14,v 15,v 18,v 17] 21 ;;
  .set 0 (v 20)

def body (pRows pBanks : ℕ) : Stmt :=
  .set 18 (M (v 12 +' k 1)) ;;
  .ite (v 18 <' M (v 12 +' k 3)) (.set 18 (M (v 12 +' k 3))) .skip ;;
  afterCountBody pRows pBanks

def afterTime (NL NR g h J cut : ℕ) : ℕ :=
  LightSourceOccurrenceArray.time (LightBlockSourceCatalog.count h J) J+
    LightSourceBandBankBatch.time NL NR g h J cut+1000

def time (NL NR g h J cut : ℕ) : ℕ :=
  LightSourceOccurrenceArray.time (LightBlockSourceCatalog.count h J) J+
    LightSourceBandBankBatch.time NL NR g h J cut+1200

def space (base NL NR g h J cut : ℕ) : ℕ :=
  max (LightOutputDecodeDigits.space (finish base NL NR g h J cut) (LightBlockSourceCatalog.count h J))
    (span h J cut)

def word (NL NR h J : ℕ) : ℕ :=
  max (LightSourceBandBankStep.word NL NR h J)
    (LightOutputDecodeDigits.word (LightBlockSourceCatalog.count h J) (scheduleSize h) J)

structure Procs (P : Program) (pMain : ℕ) where
  pRows : ℕ
  pDigits : ℕ
  pDivide : ℕ
  pBanks : ℕ
  rows : P[pRows]?=some (LightSourceOccurrenceArray.body pDigits)
  digits : P[pDigits]?=some (LightOutputDecodeDigits.body pDivide)
  divide : P[pDivide]?=some LightOutputDecodeDivide.body
  banks : LightSourceBandBankBatch.Procs P pBanks
  main : P[pMain]?=some (body pRows pBanks)

variable {lim : Limits} {P : Program} {d : ℕ}

theorem afterCount_ends {pRows pDigits pDivide pBanks : ℕ}
    (hrows : P[pRows]?=some (LightSourceOccurrenceArray.body pDigits))
    (hdigits : P[pDigits]?=some (LightOutputDecodeDigits.body pDivide))
    (hdivide : P[pDivide]?=some LightOutputDecodeDivide.body)
    (C : LightSourceBandBankBatch.Procs P pBanks)
    {μ : ℕ → ℤ} {fL fR : ℕ → ℤ} {pair NL NR g p h J cut occ maps candidates histL histR base K : ℕ}
    {shift : ℤ} (H : SourceBandPairData.Stored μ fL fR pair NL NR g p (modulus h J) shift)
    (hw : (lim.space : ℤ) ≤ lim.word) (hd : d+J*(512*h)+14 ≤ lim.depth)
    (hg : 0 < g) (hcut : cut ≤ J*(512*h)) (hK : K=SourceBandPairSlices.count NL NR g)
    (hpair : SourceBandPairData.next pair NL NR g (modulus h J) ≤ occ)
    (hocc : occ+LightBlockSourceCatalog.count h J*J ≤ base)
    (hmaps : maps+2*(512*h)*scheduleSize h ≤ occ)
    (hcandidates : candidates+scheduleSize h ≤ occ)
    (hleft : histL+LightLocalCoverSchedule.rows h*localPrime h ≤ occ)
    (hright : histR+LightLocalCoverSchedule.rows h*localPrime h ≤ occ)
    (hspace : space base NL NR g h J cut ≤ lim.space)
    (hword : (word NL NR h J : ℤ) ≤ lim.word)
    (hcover : BlockSourceCoverInput.Input μ h maps candidates histL histR) :
    Ends lim P d (afterCountBody pRows pBanks)
      ⟨frame [J,512*h,h,localPrime h,localBucketCap h,cut,modulus h J,occ,maps,candidates,histL,histR,
        pair,base,downsetCap (J*(512*h)) cut,LightBlockSourceCatalog.count h J,scheduleSize h,span h J cut,K],μ⟩
      (afterTime NL NR g h J cut) (fun σ =>
        σ.loc 0=(finish base NL NR g h J cut : ℤ) ∧
        Stored σ.mem fL fR base NL NR g h J cut occ (p : ℤ) shift ∧ Kept μ σ.mem occ) := by
  subst K
  have hm := modulus_pos h J
  have hsRows : LightOutputDecodeDigits.space (finish base NL NR g h J cut) (LightBlockSourceCatalog.count h J) ≤ lim.space :=
    (le_max_left _ _).trans hspace
  have hsSpan : span h J cut ≤ lim.space := (le_max_right _ _).trans hspace
  have hs : finish base NL NR g h J cut ≤ lim.space := by unfold LightOutputDecodeDigits.space at hsRows; omega
  have hfirst : first base ≤ finish base NL NR g h J cut := Nat.le_add_right _ _
  have hbase : base+5 ≤ lim.space := hfirst.trans hs
  have hwBanks : (LightSourceBandBankStep.word NL NR h J : ℤ) ≤ lim.word :=
    (Int.ofNat_le.mpr (le_max_left _ _)).trans hword
  have hwRows : (LightOutputDecodeDigits.word (LightBlockSourceCatalog.count h J) (scheduleSize h) J : ℤ) ≤ lim.word :=
    (Int.ofNat_le.mpr (le_max_right _ _)).trans hword
  have hNL := BandPartition.size_le NL g
  have hNR := BandPartition.size_le NR g
  have hcount : SourceBandPairSlices.count NL NR g ≤ NL+NR := by unfold SourceBandPairSlices.count; omega
  have hcountWord : (SourceBandPairSlices.count NL NR g : ℤ) ≤ lim.word :=
    (Int.ofNat_le.mpr (show SourceBandPairSlices.count NL NR g ≤ LightSourceBandBankStep.word NL NR h J by
      unfold LightSourceBandBankStep.word; omega)).trans hwBanks
  have h32 : (32 : ℤ) ≤ lim.word := by unfold LightSourceBandBankStep.word at hwBanks; omega
  have hendAddr : (first base : ℤ)+(SourceBandPairSlices.count NL NR g : ℤ)*(span h J cut : ℤ) ≤ lim.word :=
    (by exact_mod_cast hs : (first base : ℤ)+(SourceBandPairSlices.count NL NR g : ℤ)*(span h J cut : ℤ) ≤ lim.space).trans hw
  have hendNonneg : (0 : ℤ) ≤ (SourceBandPairSlices.count NL NR g : ℤ)*(span h J cut : ℤ) := by positivity
  unfold afterCountBody afterTime
  (focus
    (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
    refine Ends.setToThen (first base : ℕ) ?_ ?_ ?_
    on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, first] <;> first | omega | (ring_nf; omega)) | omega | (simp [first] <;> first | omega | (ring_nf; omega)))
    on_goal -1 => (focus
                    try have := Std.space_le (by assumption)
                    try have := Std.const_le (by assumption)
                    simp [Limits.Addr, abs_le, -abs_mul, first] <;> omega)
    try with_unfolding_none refine Ends.skip ?_)
  (focus
    (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
    refine Ends.setToThen (finish base NL NR g h J cut : ℕ) ?_ ?_ ?_
    on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, finish,baseAt] <;> first | omega | (ring_nf; omega)) | omega | (simp [finish,baseAt] <;> first | omega | (ring_nf; omega)))
    on_goal -1 => (focus
                    try have := Std.space_le (by assumption)
                    try have := Std.const_le (by assumption)
                    simp [Limits.Addr, abs_le, -abs_mul, finish,baseAt] <;> omega)
    try with_unfolding_none refine Ends.skip ?_)
  have hrunRows := LightSourceOccurrenceArray.meets (d := d+1) (μ := μ)
    (N := LightBlockSourceCatalog.count h J) (J := J) (m := scheduleSize h) (dst := occ)
    (work := finish base NL NR g h J cut) hrows hdigits hdivide hw (by omega)
    (OutputDecodeRecords.schedule_pos h) (by unfold first at hfirst; omega) hsRows hwRows
  (focus
    (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
    first | refine Ends.callToThen (hrunRows _ (by omega)) ?_ ?_ ?_ ?_ | refine Ends.callToThen (hrunRows) ?_ ?_ ?_ ?_
    on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] <;> first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega)))
    on_goal -1 => omega
    on_goal -1 => (focus
                    try have := Std.space_le (by assumption)
                    try have := Std.const_le (by assumption)
                    simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
    on_goal -1 => (rintro r ν₁ ⟨rows,keptRows⟩ <;> try with_unfolding_none refine Ends.skip ?_))
  (focus
    (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
    refine Ends.storeToThen (base) (first base : ℕ) ?_ ?_ ?_
    on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] <;> first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega)))
    on_goal -1 => (focus
                    try have := Std.space_le (by assumption)
                    try have := Std.const_le (by assumption)
                    simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
    try with_unfolding_none refine Ends.skip ?_)
  (focus
    (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
    refine Ends.storeToThen (base+1) (SourceBandPairSlices.count NL NR g : ℕ) ?_ ?_ ?_
    on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] <;> first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega)))
    on_goal -1 => (focus
                    try have := Std.space_le (by assumption)
                    try have := Std.const_le (by assumption)
                    simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
    try with_unfolding_none refine Ends.skip ?_)
  (focus
    (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
    refine Ends.storeToThen (base+2) (span h J cut : ℕ) ?_ ?_ ?_
    on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] <;> first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega)))
    on_goal -1 => (focus
                    try have := Std.space_le (by assumption)
                    try have := Std.const_le (by assumption)
                    simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
    try with_unfolding_none refine Ends.skip ?_)
  (focus
    (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
    refine Ends.storeToThen (base+3) (finish base NL NR g h J cut : ℕ) ?_ ?_ ?_
    on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] <;> first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega)))
    on_goal -1 => (focus
                    try have := Std.space_le (by assumption)
                    try have := Std.const_le (by assumption)
                    simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
    try with_unfolding_none refine Ends.skip ?_)
  (focus
    (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
    refine Ends.storeToThen (base+4) (occ : ℕ) ?_ ?_ ?_
    on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] <;> first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega)))
    on_goal -1 => (focus
                    try have := Std.space_le (by assumption)
                    try have := Std.const_le (by assumption)
                    simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
    try with_unfolding_none refine Ends.skip ?_)
  let ν₂ := Function.update (Function.update (Function.update (Function.update (Function.update ν₁ base
    (first base : ℤ)) (base+1) (SourceBandPairSlices.count NL NR g : ℤ)) (base+2) (span h J cut : ℤ))
    (base+3) (finish base NL NR g h J cut : ℤ)) (base+4) (occ : ℤ)
  have keptHeads : Kept ν₁ ν₂ base := by
    intro a ha
    dsimp only [ν₂]
    repeat' rw [Function.update_of_ne (by omega)]
  have headData : Seg ν₂ base (header base NL NR g h J cut occ) := by
    intro i hi
    have hi' : i < 5 := by simpa only [header,List.length_cons,List.length_nil] using hi
    interval_cases i <;> simp [ν₂,header]
  have H₁ := H.of_kept hm keptRows hpair
  have H₂ := H₁.of_kept hm keptHeads (by omega)
  have cover₁ := hcover.of_kept keptRows hmaps hcandidates hleft hright
  have cover₂ := cover₁.of_kept keptHeads (by omega) (by omega) (by omega) (by omega)
  have rows₂ : ∀ k < LightBlockSourceCatalog.count h J, ∀ j < J,
      ν₂ (occ+k*J+j)=((OutputDecodeOrder.indices (scheduleSize h) J k).getD j 0 : ℤ) := by
    intro k hk j hj
    have hp := Nat.mul_le_mul_right J (show k+1 ≤ LightBlockSourceCatalog.count h J by omega)
    exact (keptHeads _ (by nlinarith)).trans (rows k hk j hj)
  have occurrenceRows : ∀ k < LightBlockSourceCatalog.count h J, ∀ j < J,
      ν₂ (occ+k*J+j)=(occurrenceIndices (outputOccurrences (representative h J k)) j : ℤ) := by
    intro k hk j hj
    rw [row_coordinate hj]
    exact rows₂ k hk j hj
  have hrunBanks := C.meets (d := d+1) (μ := ν₂) (base := first base)
    H₂ hw (by omega) hg hcut (by unfold first; omega) (by unfold first; omega)
    (by unfold first; omega) (by unfold first; omega) (by unfold first; omega) (by unfold first; omega)
    hs hwBanks occurrenceRows cover₂
  (focus
    (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
    first | refine Ends.callToThen (hrunBanks _ (by omega)) ?_ ?_ ?_ ?_ | refine Ends.callToThen (hrunBanks) ?_ ?_ ?_ ?_
    on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] <;> first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega)))
    on_goal -1 => omega
    on_goal -1 => (focus
                    try have := Std.space_le (by assumption)
                    try have := Std.const_le (by assumption)
                    simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
    on_goal -1 => (rintro result ν₃ ⟨banks,keptBanks⟩ <;> try with_unfolding_none refine Ends.skip ?_))
  (focus
    (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
    refine Ends.setToThen (finish base NL NR g h J cut : ℕ) ?_ ?_ ?_
    on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] <;> first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega)))
    on_goal -1 => (focus
                    try have := Std.space_le (by assumption)
                    try have := Std.const_le (by assumption)
                    simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
    try with_unfolding_none refine Ends.skip ?_)
  refine ⟨rfl,⟨?_,banks,?_⟩,?_⟩
  · intro i hi
    have hi' : i < 5 := by simpa only [header,List.length_cons,List.length_nil] using hi
    exact (keptBanks _ (by unfold first; omega)).trans (headData i hi)
  · intro k hk j hj
    have hp := Nat.mul_le_mul_right J (show k+1 ≤ LightBlockSourceCatalog.count h J by omega)
    exact (keptBanks _ (by unfold first; nlinarith)).trans (rows₂ k hk j hj)
  · intro a ha
    exact (keptBanks a (by unfold first; omega)).trans
      ((keptHeads a (by omega)).trans (keptRows a ha))

theorem Procs.meets {pMain : ℕ} (C : Procs P pMain)
    {μ : ℕ → ℤ} {fL fR : ℕ → ℤ} {pair NL NR g p h J cut occ maps candidates histL histR base : ℕ}
    {shift : ℤ} (H : SourceBandPairData.Stored μ fL fR pair NL NR g p (modulus h J) shift)
    (hw : (lim.space : ℤ) ≤ lim.word) (hd : d+J*(512*h)+14 ≤ lim.depth)
    (hg : 0 < g) (hcut : cut ≤ J*(512*h))
    (hpair : SourceBandPairData.next pair NL NR g (modulus h J) ≤ occ)
    (hocc : occ+LightBlockSourceCatalog.count h J*J ≤ base)
    (hmaps : maps+2*(512*h)*scheduleSize h ≤ occ)
    (hcandidates : candidates+scheduleSize h ≤ occ)
    (hleft : histL+LightLocalCoverSchedule.rows h*localPrime h ≤ occ)
    (hright : histR+LightLocalCoverSchedule.rows h*localPrime h ≤ occ)
    (hspace : space base NL NR g h J cut ≤ lim.space)
    (hword : (word NL NR h J : ℤ) ≤ lim.word)
    (hcover : BlockSourceCoverInput.Input μ h maps candidates histL histR) :
    Meets lim P pMain d
      [J,512*h,h,localPrime h,localBucketCap h,cut,modulus h J,occ,maps,candidates,histL,histR,
        pair,base,downsetCap (J*(512*h)) cut,LightBlockSourceCatalog.count h J,scheduleSize h,span h J cut]
      μ (time NL NR g h J cut) (fun r ν =>
        r=(finish base NL NR g h J cut : ℤ) ∧
        Stored ν fL fR base NL NR g h J cut occ (p : ℤ) shift ∧ Kept μ ν occ) := by
  obtain ⟨_,hcountL,_,hcountR,_⟩ := SourceBandPairSlices.heads_read H
  have hsRows : LightOutputDecodeDigits.space (finish base NL NR g h J cut) (LightBlockSourceCatalog.count h J) ≤ lim.space :=
    (le_max_left _ _).trans hspace
  have hs : finish base NL NR g h J cut ≤ lim.space := by unfold LightOutputDecodeDigits.space at hsRows; omega
  have hfirst : first base ≤ finish base NL NR g h J cut := Nat.le_add_right _ _
  have hbaseSpace : base+5 ≤ lim.space := hfirst.trans hs
  have ho := SourceBandPairData.ordered pair NL NR g (modulus h J)
  have hhead : pair+8 ≤ base := by unfold SourceBandPairData.leftBase at ho; omega
  have hwBanks : (LightSourceBandBankStep.word NL NR h J : ℤ) ≤ lim.word :=
    (Int.ofNat_le.mpr (le_max_left _ _)).trans hword
  have hNL := BandPartition.size_le NL g
  have hNR := BandPartition.size_le NR g
  have hcountWordL : (BandPartition.size NL g : ℤ) ≤ lim.word :=
    (Int.ofNat_le.mpr (show BandPartition.size NL g ≤ LightSourceBandBankStep.word NL NR h J by
      unfold LightSourceBandBankStep.word; omega)).trans hwBanks
  have hcountWordR : (BandPartition.size NR g : ℤ) ≤ lim.word :=
    (Int.ofNat_le.mpr (show BandPartition.size NR g ≤ LightSourceBandBankStep.word NL NR h J by
      unfold LightSourceBandBankStep.word; omega)).trans hwBanks
  have h32 : (32 : ℤ) ≤ lim.word := by unfold LightSourceBandBankStep.word at hwBanks; omega
  have haddr1 : ((pair : ℤ)+1).toNat=pair+1 := by omega
  have haddr3 : ((pair : ℤ)+3).toNat=pair+3 := by omega
  have htime : afterTime NL NR g h J cut=
      LightSourceOccurrenceArray.time (LightBlockSourceCatalog.count h J) J+
        LightSourceBandBankBatch.time NL NR g h J cut+1000 := rfl
  apply Meets.of_body C.main
  unfold body time
  (focus
    (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
    refine Ends.setToThen (BandPartition.size NL g : ℕ) ?_ ?_ ?_
    on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hcountL,haddr1] <;> first | omega | (ring_nf; omega)) | omega | (simp [hcountL,haddr1] <;> first | omega | (ring_nf; omega)))
    on_goal -1 => (focus
                    try have := Std.space_le (by assumption)
                    try have := Std.const_le (by assumption)
                    simp [Limits.Addr, abs_le, -abs_mul, hcountL,haddr1] <;> omega)
    try with_unfolding_none refine Ends.skip ?_)
  (focus
    (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
    refine Ends.iteIffThen ((BandPartition.size NL g : ℤ) < (BandPartition.size NR g : ℤ)) (fun hy => ?_) (fun hn => ?_) ?_ ?_
    on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hcountR,haddr3] <;> first | omega | (ring_nf; omega)) | omega | (simp [hcountR,haddr3] <;> first | omega | (ring_nf; omega)))
    on_goal -1 => (focus
                    try have := Std.space_le (by assumption)
                    try have := Std.const_le (by assumption)
                    simp [Limits.Addr, abs_le, -abs_mul, hcountR,haddr3] <;> omega)
    all_goals (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_))
  · have hK : BandPartition.size NR g=SourceBandPairSlices.count NL NR g := by
      unfold SourceBandPairSlices.count
      omega
    (focus
      (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
      refine Ends.setToThen (BandPartition.size NR g : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hcountR,haddr3] <;> first | omega | (ring_nf; omega)) | omega | (simp [hcountR,haddr3] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => (focus
                      try have := Std.space_le (by assumption)
                      try have := Std.const_le (by assumption)
                      simp [Limits.Addr, abs_le, -abs_mul, hcountR,haddr3] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
    (focus (refine Ends.pieceLast (afterCount_ends C.rows C.digits C.divide C.banks H hw hd hg hcut hK
      hpair hocc hmaps hcandidates hleft hright hspace hword hcover) (fun _ h => h) ?_; on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] <;> first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega)))))
  · have hK : BandPartition.size NL g=SourceBandPairSlices.count NL NR g := by
      unfold SourceBandPairSlices.count
      omega
    (focus (refine Ends.pieceLast (afterCount_ends C.rows C.digits C.divide C.banks H hw hd hg hcut hK
      hpair hocc hmaps hcandidates hleft hright hspace hword hcover) (fun _ h => h) ?_; on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] <;> first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega)))))

end ThreeSum.LightSourceBandBanks
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/


