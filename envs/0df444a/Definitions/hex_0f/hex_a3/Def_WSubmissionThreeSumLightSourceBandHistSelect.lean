-- Prove2me | Definitions.hex_0f.hex_a3.Def_WSubmissionThreeSumLightSourceBandHistSelect
-- name    : WSubmissionThreeSumLightSourceBandHistSelect
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-14T17:27:00.95594+00:00
-- url     : https://prove2.me/theorems/0fa39c90-c6de-51fb-afc6-b1a5f77560ff
-- title:
--   W module Submission.ThreeSum.LightSourceBandHistSelect
-- statement:
--   Deterministic integer 3SUM in O(n^1.9202794081847461) word-RAM time: a single word-RAM program decides 3SUM on every instance, and for every kappa its running time is O(n^r) with r = 19202794081847461/10^16 on inputs of polynomial magnitude, for all sufficiently large word sizes. The internal threshold is 1920279408184742288378697551909589122/10^36, strictly below the stated rational. mvp593/math 3sum.
-- source:
--   mvp593/math 3sum/publish (Apache-2.0; Wang Jiong-han weighted cache, c0ldzy17/floration ternary construction, Wharton/Bojnal; benchmark Alman-Vassilevska Williams via Anthropic). Lean v4.33.1 native. Internal exponent 1920279408184742288378697551909589122/10^36; mission specialization at 19202794081847461/10^16 by norm_num.

import Definitions.hex_32.hex_eb.Def_WSubmissionThreeSumSourceBandPairSlices
import Definitions.hex_6a.hex_7b.Def_WSubmissionThreeSumApspLangRegions
import Definitions.hex_ba.hex_ac.Def_WSubmissionThreeSumApspLangTactics
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

/-! # Actual constant-time retained histogram selection with empty padding -/

namespace ThreeSum.LightSourceBandHistSelect

open Light BandPartition SourceBandPairData SourceBandPairSlices

set_option maxHeartbeats 2500000
set_option maxRecDepth 12000

def finishBody : Stmt := .store (v 2) (v 3) ;; .store (v 2 +' k 1) (v 4)

def rightBody : Stmt :=
  .ite (v 1 <' M (v 0 +' k 3))
    (.set 4 (M (M (v 0 +' k 2) +' k 6 *' v 1 +' k 3))) .skip ;;
  finishBody

/-- The pair-catalog header, common band index, and two temporary cells. -/
def body : Stmt :=
  .set 3 (M (v 0 +' k 4)) ;;
  .set 4 (M (v 0 +' k 4)) ;;
  .ite (v 1 <' M (v 0 +' k 1))
    (.set 3 (M (M (v 0) +' k 6 *' v 1 +' k 3))) .skip ;;
  rightBody

variable {lim : Limits} {P : Program} {d : ℕ}

theorem finish_ends {μ : ℕ → ℤ} {pair i dst left right : ℕ}
    (hw : (lim.space : ℤ) ≤ lim.word) (hs : dst+2 ≤ lim.space)
    (hl : left ≤ lim.space) (hr : right ≤ lim.space) :
    Ends lim P d finishBody ⟨frame [pair,i,dst,left,right],μ⟩ 40
      (fun σ => σ.mem dst=(left : ℤ) ∧ σ.mem (dst+1)=(right : ℤ) ∧ Kept μ σ.mem dst) := by
  unfold finishBody
  (focus
    (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
    refine Ends.storeToThen (dst) (left : ℕ) ?_ ?_ ?_
    on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] <;> first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega)))
    on_goal -1 => (focus
                    try have := Std.space_le (by assumption)
                    try have := Std.const_le (by assumption)
                    simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
    try with_unfolding_none refine Ends.skip ?_)
  (focus
    (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
    refine Ends.storeToThen (dst+1) (right : ℕ) ?_ ?_ ?_
    on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] <;> first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega)))
    on_goal -1 => (focus
                    try have := Std.space_le (by assumption)
                    try have := Std.const_le (by assumption)
                    simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
    try with_unfolding_none refine Ends.skip ?_)
  dsimp only
  refine ⟨?_,?_,?_⟩
  · rw [Function.update_of_ne (by omega),Function.update_self]
  · exact Function.update_self _ _ _
  · intro a ha
    rw [Function.update_of_ne (by omega),Function.update_of_ne (by omega)]

theorem right_ends {μ : ℕ → ℤ} {fL fR : ℕ → ℤ} {pair NL NR g p m i dst left : ℕ} {shift : ℤ}
    (H : Stored μ fL fR pair NL NR g p m shift)
    (hw : (lim.space : ℤ) ≤ lim.word) (hm : 0 < m)
    (hb : next pair NL NR g m ≤ dst) (hs : dst+2 ≤ lim.space)
    (hwN : ((NL+NR+i+6 : ℕ) : ℤ) ≤ lim.word) (hl : left ≤ lim.space) :
    Ends lim P d rightBody
      ⟨frame [pair,i,dst,left,zeroBase pair NL NR g m],μ⟩ 200
      (fun σ => σ.mem dst=(left : ℤ) ∧
        σ.mem (dst+1)=(histRight pair NL NR g m i : ℤ) ∧ Kept μ σ.mem dst) := by
  obtain ⟨hbaseL,hcountL,hbaseR,hcountR,hzero,_⟩ := heads_read H
  have ho := ordered pair NL NR g m
  have hcounts := size_le NR g
  have hcountWord : (size NR g : ℤ) ≤ lim.word :=
    (Int.ofNat_le.mpr (show size NR g ≤ NL+NR+i+6 by omega)).trans hwN
  have hindexWord : (i : ℤ) ≤ lim.word :=
    (Int.ofNat_le.mpr (by omega : i ≤ NL+NR+i+6)).trans hwN
  have h6 : (6 : ℤ) ≤ lim.word := by omega
  have hheadBound : pair+8 ≤ dst := by unfold leftBase at ho; omega
  have hzeroBound : zeroBase pair NL NR g m ≤ lim.space := by omega
  have htarget := right_end pair NL NR g m i
  have haddr2 : ((pair : ℤ)+2).toNat=pair+2 := by omega
  have haddr3 : ((pair : ℤ)+3).toNat=pair+3 := by omega
  unfold rightBody
  (focus
    (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
    refine Ends.iteIffThen ((i : ℤ) < (size NR g : ℤ)) (fun hy => ?_) (fun hn => ?_) ?_ ?_
    on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hcountR,haddr3] <;> first | omega | (ring_nf; omega)) | omega | (simp [hcountR,haddr3] <;> first | omega | (ring_nf; omega)))
    on_goal -1 => (focus
                    try have := Std.space_le (by assumption)
                    try have := Std.const_le (by assumption)
                    simp [Limits.Addr, abs_le, -abs_mul, hcountR,haddr3] <;> omega)
    all_goals (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_))
  · have hi : i < size NR g := by omega
    have hhead := SourceBandLayout.header_end (base := rightBase pair NL g m) (m := m) hi
    have hend := SourceBandLayout.flat_end_le_work (base := rightBase pair NL g m) (m := m) hi
    change SourceBandLayout.flat (rightBase pair NL g m) NR g m i+SourceBandLayout.cap NR g ≤
      zeroBase pair NL NR g m at hend
    unfold SourceBandLayout.flat SourceBandLayout.cursor SourceBandLayout.offsets SourceBandLayout.codes at hend
    have haddr : ((rightBase pair NL g m : ℤ)+6*(i : ℤ)+3).toNat=rightBase pair NL g m+6*i+3 := by omega
    have haddrWord : (rightBase pair NL g m : ℤ)+6*(i : ℤ)+3 < lim.space := by exact_mod_cast (by omega : rightBase pair NL g m+6*i+3 < lim.space)
    have hprod : (6 : ℤ)*(i : ℤ) ≤ lim.word := by omega
    have hread := (H.right i hi).headHist
    have he : histRight pair NL NR g m i=SourceBandLayout.hist (rightBase pair NL g m) NR g m i := by
      simp only [histRight,histogramPtr,if_pos hi]
    (focus
      (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
      refine Ends.setToThen (SourceBandLayout.hist (rightBase pair NL g m) NR g m i : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hbaseR,haddr2,haddr,hread] <;> first | omega | (ring_nf; omega)) | omega | (simp [hbaseR,haddr2,haddr,hread] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => (focus
                      try have := Std.space_le (by assumption)
                      try have := Std.const_le (by assumption)
                      simp [Limits.Addr, abs_le, -abs_mul, hbaseR,haddr2,haddr,hread] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
    rw [he]
    (focus (refine Ends.pieceLast (finish_ends hw hs hl (by omega)) (fun _ h => h) ?_; on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] <;> first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega)))))
  · have hi : ¬ i < size NR g := by omega
    have he : histRight pair NL NR g m i=zeroBase pair NL NR g m := by
      simp only [histRight,histogramPtr,if_neg hi]
    rw [he]
    (focus (refine Ends.pieceLast (finish_ends hw hs hl hzeroBound) (fun _ h => h) ?_; on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] <;> first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega)))))

theorem meets {pMain : ℕ} (hmain : P[pMain]?=some body)
    {μ : ℕ → ℤ} {fL fR : ℕ → ℤ} {pair NL NR g p m i dst : ℕ} {shift : ℤ}
    (H : Stored μ fL fR pair NL NR g p m shift)
    (hw : (lim.space : ℤ) ≤ lim.word) (hm : 0 < m)
    (hb : next pair NL NR g m ≤ dst) (hs : dst+2 ≤ lim.space)
    (hwN : ((NL+NR+i+6 : ℕ) : ℤ) ≤ lim.word) :
    Meets lim P pMain d [pair,i,dst] μ 400
      (fun _ ν => ν dst=(histLeft pair NL NR g m i : ℤ) ∧
        ν (dst+1)=(histRight pair NL NR g m i : ℤ) ∧ Kept μ ν dst) := by
  obtain ⟨hbaseL,hcountL,hbaseR,hcountR,hzero,_⟩ := heads_read H
  have ho := ordered pair NL NR g m
  have hcounts := size_le NL g
  have hcountWord : (size NL g : ℤ) ≤ lim.word :=
    (Int.ofNat_le.mpr (show size NL g ≤ NL+NR+i+6 by omega)).trans hwN
  have hindexWord : (i : ℤ) ≤ lim.word :=
    (Int.ofNat_le.mpr (by omega : i ≤ NL+NR+i+6)).trans hwN
  have h6 : (6 : ℤ) ≤ lim.word := by omega
  have hheadBound : pair+8 ≤ dst := by unfold leftBase at ho; omega
  have hzeroBound : zeroBase pair NL NR g m ≤ lim.space := by omega
  have htarget := left_end pair NL NR g m i
  have haddr1 : ((pair : ℤ)+1).toNat=pair+1 := by omega
  have haddr4 : ((pair : ℤ)+4).toNat=pair+4 := by omega
  apply Meets.of_body hmain
  unfold body
  (focus
    (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
    refine Ends.setToThen (zeroBase pair NL NR g m : ℕ) ?_ ?_ ?_
    on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hzero,haddr4] <;> first | omega | (ring_nf; omega)) | omega | (simp [hzero,haddr4] <;> first | omega | (ring_nf; omega)))
    on_goal -1 => (focus
                    try have := Std.space_le (by assumption)
                    try have := Std.const_le (by assumption)
                    simp [Limits.Addr, abs_le, -abs_mul, hzero,haddr4] <;> omega)
    try with_unfolding_none refine Ends.skip ?_)
  (focus
    (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
    refine Ends.setToThen (zeroBase pair NL NR g m : ℕ) ?_ ?_ ?_
    on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hzero,haddr4] <;> first | omega | (ring_nf; omega)) | omega | (simp [hzero,haddr4] <;> first | omega | (ring_nf; omega)))
    on_goal -1 => (focus
                    try have := Std.space_le (by assumption)
                    try have := Std.const_le (by assumption)
                    simp [Limits.Addr, abs_le, -abs_mul, hzero,haddr4] <;> omega)
    try with_unfolding_none refine Ends.skip ?_)
  (focus
    (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
    refine Ends.iteIffThen ((i : ℤ) < (size NL g : ℤ)) (fun hy => ?_) (fun hn => ?_) ?_ ?_
    on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hcountL,haddr1] <;> first | omega | (ring_nf; omega)) | omega | (simp [hcountL,haddr1] <;> first | omega | (ring_nf; omega)))
    on_goal -1 => (focus
                    try have := Std.space_le (by assumption)
                    try have := Std.const_le (by assumption)
                    simp [Limits.Addr, abs_le, -abs_mul, hcountL,haddr1] <;> omega)
    all_goals (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_))
  · have hi : i < size NL g := by omega
    have hhead := SourceBandLayout.header_end (base := leftBase pair) (m := m) hi
    have hend := SourceBandLayout.flat_end_le_work (base := leftBase pair) (m := m) hi
    change SourceBandLayout.flat (leftBase pair) NL g m i+SourceBandLayout.cap NL g ≤
      rightBase pair NL g m at hend
    unfold SourceBandLayout.flat SourceBandLayout.cursor SourceBandLayout.offsets SourceBandLayout.codes at hend
    have haddr : ((leftBase pair : ℤ)+6*(i : ℤ)+3).toNat=leftBase pair+6*i+3 := by omega
    have haddrWord : (leftBase pair : ℤ)+6*(i : ℤ)+3 < lim.space := by exact_mod_cast (by omega : leftBase pair+6*i+3 < lim.space)
    have hprod : (6 : ℤ)*(i : ℤ) ≤ lim.word := by omega
    have hread := (H.left i hi).headHist
    have he : histLeft pair NL NR g m i=SourceBandLayout.hist (leftBase pair) NL g m i := by
      simp only [histLeft,histogramPtr,if_pos hi]
    (focus
      (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
      refine Ends.setToThen (SourceBandLayout.hist (leftBase pair) NL g m i : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hbaseL,haddr,hread] <;> first | omega | (ring_nf; omega)) | omega | (simp [hbaseL,haddr,hread] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => (focus
                      try have := Std.space_le (by assumption)
                      try have := Std.const_le (by assumption)
                      simp [Limits.Addr, abs_le, -abs_mul, hbaseL,haddr,hread] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
    rw [he]
    (focus (refine Ends.pieceLast (right_ends H hw hm hb hs hwN (by omega)) (fun _ h => h) ?_; on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] <;> first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega)))))
  · have hi : ¬ i < size NL g := by omega
    have he : histLeft pair NL NR g m i=zeroBase pair NL NR g m := by
      simp only [histLeft,histogramPtr,if_neg hi]
    rw [he]
    (focus (refine Ends.pieceLast (right_ends H hw hm hb hs hwN hzeroBound) (fun _ h => h) ?_; on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] <;> first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega)))))

def program : Program := [body]

end ThreeSum.LightSourceBandHistSelect
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/


