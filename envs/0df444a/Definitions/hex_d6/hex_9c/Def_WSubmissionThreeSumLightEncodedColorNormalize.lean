-- Prove2me | Definitions.hex_d6.hex_9c.Def_WSubmissionThreeSumLightEncodedColorNormalize
-- name    : WSubmissionThreeSumLightEncodedColorNormalize
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-14T19:20:54.304195+00:00
-- url     : https://prove2.me/theorems/d69c8078-d5f6-504a-8244-2e480b1461a8
-- title:
--   W module Submission.ThreeSum.LightEncodedColorNormalize
-- statement:
--   Deterministic integer 3SUM in O(n^1.9202794081847461) word-RAM time: a single word-RAM program decides 3SUM on every instance, and for every kappa its running time is O(n^r) with r = 19202794081847461/10^16 on inputs of polynomial magnitude, for all sufficiently large word sizes. The internal threshold is 1920279408184742288378697551909589122/10^36, strictly below the stated rational. mvp593/math 3sum.
-- source:
--   mvp593/math 3sum/publish (Apache-2.0; Wang Jiong-han weighted cache, c0ldzy17/floration ternary construction, Wharton/Bojnal; benchmark Alman-Vassilevska Williams via Anthropic). Lean v4.33.1 native. Internal exponent 1920279408184742288378697551909589122/10^36; mission specialization at 19202794081847461/10^16 by norm_num.

import Definitions.hex_80.hex_6a.Def_WSubmissionThreeSumEncodedColorNormalizedData
import Definitions.hex_20.hex_42.Def_WSubmissionThreeSumLightEncodedColorLayout
import Definitions.hex_0f.hex_1e.Def_WSubmissionThreeSumLightColorParametersCosts
import Definitions.hex_6a.hex_7b.Def_WSubmissionThreeSumApspLangRegions
import Definitions.hex_ae.hex_c2.Def_WSubmissionThreeSumApspLangLibSqrt
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

/-! # Selected-color normalization from actual parameter and color rows -/

namespace ThreeSum.LightEncodedColorNormalize

open Light Scales BandScales ColorClassLists EncodedColorLayout EncodedColorNormalizedData

set_option maxHeartbeats 2600000
set_option maxRecDepth 14000

/-- src,n,parameter header,color row,first free address. -/
def body (pLayout pColor : ℕ) : Stmt :=
  .set 5 (M (v 2) +' k 1) ;;
  .set 6 (M (v 2 +' k 17)) ;;
  .call pLayout [v 1,v 6,v 4] 7 ;;
  .set 8 (v 4 +' k 8) ;;
  .set 9 (v 8 +' v 1) ;;
  .set 10 (v 9 +' v 1 +' k 1) ;;
  .set 11 (v 10 +' v 1 +' k 1) ;;
  .set 12 (M (v 4)) ;;
  .set 13 (M (v 4 +' k 1)) ;;
  .set 14 (M (v 4 +' k 2)) ;;
  .set 15 (M (v 4 +' k 3)) ;;
  .set 16 (M (v 4 +' k 4)) ;;
  .set 17 (M (v 4 +' k 5)) ;;
  .set 18 (M (v 4 +' k 6)) ;;
  .set 19 (M (v 4 +' k 7)) ;;
  .set 20 (v 17 +' k 2 +' k 2 *' v 1) ;;
  .set 21 (M (v 3)) ;;
  .set 22 (M (v 3 +' k 1)) ;;
  .set 23 (M (v 3 +' k 2)) ;;
  .set 24 (M (v 3 +' k 3)) ;;
  .set 25 (M (v 3 +' k 4)) ;;
  .set 26 (M (v 3 +' k 5)) ;;
  .call pColor [v 0,v 1,v 5,v 21,v 22,v 23,v 24,v 25,v 26,v 8,v 9,v 10,v 11,v 6,
    v 12,v 13,v 14,v 15,v 16,v 17,v 20,v 18,v 19] 27 ;;
  .store (v 7) (v 27) ;;
  .set 0 (v 7)

def program : Program := LightBandRawAColor.program ++ [LightEncodedColorLayout.body 9,body 44 43]

theorem program_length : program.length=46 := rfl

def time (n : ℕ) : ℕ := LightEncodedColorLayout.time n (bandSize n)+
  LightBandRawAColor.time (inputBits n+1) n (bandSize n)+1200

def space (free n : ℕ) : ℕ :=
  LightBandRawAColor.space (tables free n) (vals free n (bandSize n)) (inputBits n+1) n (bandSize n)+1

def word (n U : ℕ) : ℕ :=
  LightBandRawAColor.word (inputBits n+1) n (bandSize n) U+
    LightEncodedColorLayout.word n (bandSize n)+(inputBits n+1)+100

variable {lim : Limits} {d : ℕ}

theorem program_meets {μ : ℕ → ℤ} {src n params row free U : ℕ}
    (color : Coloring.Parameter (inputBits n+1)) (x : Fin n → ℤ)
    (hw : (lim.space : ℤ) ≤ lim.word) (hn : 0 < n)
    (hsrc : src+n ≤ free) (hparams : params+19 ≤ free) (hrow : row+6 ≤ free)
    (hspace : space free n ≤ lim.space) (hword : (word n U : ℤ) ≤ lim.word)
    (hd : d+LightBandRawAColor.depth (inputBits n+1) n (bandSize n)+2 ≤ lim.depth)
    (hread : Seg μ src (List.ofFn x)) (hbound : ∀ i, |x i| ≤ (U : ℤ))
    (hparameters : Seg μ params (LightParameterInit.values n))
    (hcolor : Seg μ row (ColorParameters.fields color)) :
    Meets lim program 45 d [src,n,params,row,free] μ (time n)
      (fun r ν => r=(normalizedEnd free n (bandSize n) : ℤ) ∧
        EncodedColorNormalizedData.Output ν free n color x ∧ Kept μ ν free) := by
  have hColorSpace : LightBandRawAColor.space (tables free n) (vals free n (bandSize n))
      (inputBits n+1) n (bandSize n) ≤ lim.space := by unfold space at hspace; omega
  have hEnd : normalizedEnd free n (bandSize n)+1 ≤ lim.space := by
    have hh : normalizedEnd free n (bandSize n) ≤
        LightBandRawAColor.space (tables free n) (vals free n (bandSize n)) (inputBits n+1) n (bandSize n) :=
      le_max_right _ _
    unfold space at hspace
    omega
  have hbaseLinear : free+17+13*n ≤ lim.space := by
    unfold normalizedEnd LightBandRawA.space LightBandRawA.positionBase LightBandRawA.ownerBase
      LightBandRawA.capacity vals rec tables ce cv be bv ae av class2 class1 class0 colors at hEnd
    omega
  have hbaseLinearZ : (free : ℤ)+17+13*(n : ℤ) ≤ lim.word :=
    (by exact_mod_cast hbaseLinear : _ ≤ (lim.space : ℤ)).trans hw
  have hcap : bandSize n*ColorBandBounds.count n (bandSize n) ≤ normalizedEnd free n (bandSize n) := by
    unfold normalizedEnd LightBandRawA.space LightBandRawA.positionBase LightBandRawA.ownerBase LightBandRawA.capacity
    omega
  have hCW : (LightBandRawAColor.word (inputBits n+1) n (bandSize n) U : ℤ) ≤ lim.word :=
    (Int.ofNat_le.mpr (by unfold word; omega)).trans hword
  have hLW : (LightEncodedColorLayout.word n (bandSize n) : ℤ) ≤ lim.word :=
    (Int.ofNat_le.mpr (by unfold word; omega)).trans hword
  have hWNat : inputBits n+1 ≤ word n U := by unfold word; omega
  have hW : ((inputBits n+1 : ℕ) : ℤ) ≤ lim.word := (Int.ofNat_le.mpr hWNat).trans hword
  have hG : (bandSize n : ℤ) ≤ lim.word :=
    (Int.ofNat_le.mpr (by unfold LightEncodedColorLayout.word; omega)).trans hLW
  have hFew : (4 : ℤ) ≤ lim.word := by
    have hh : (4 : ℕ) ≤ word n U := by unfold word; omega
    exact (Int.ofNat_le.mpr hh).trans hword
  have hfree := free_le_normalizedEnd free n (bandSize n)
  obtain ⟨hav,hae,hbv,hbe,hcv,hce,htables,hrecords⟩ := normalized_ends_before_count free n (bandSize n)
  obtain ⟨hbits,_,_,_,_,hband,_⟩ := EncodedColorParameterData.reads hparameters
  have hParam17 : ((params : ℤ)+17).toNat=params+17 := by omega
  have add1 : ((free : ℤ)+1).toNat=free+1 := by omega
  have add2 : ((free : ℤ)+2).toNat=free+2 := by omega
  have add3 : ((free : ℤ)+3).toNat=free+3 := by omega
  have add4 : ((free : ℤ)+4).toNat=free+4 := by omega
  have add5 : ((free : ℤ)+5).toNat=free+5 := by omega
  have add6 : ((free : ℤ)+6).toNat=free+6 := by omega
  have add7 : ((free : ℤ)+7).toNat=free+7 := by omega
  have hrow1 : ((row : ℤ)+1).toNat=row+1 := by omega
  have hrow2 : ((row : ℤ)+2).toNat=row+2 := by omega
  have hrow3 : ((row : ℤ)+3).toNat=row+3 := by omega
  have hrow4 : ((row : ℤ)+4).toNat=row+4 := by omega
  have hrow5 : ((row : ℤ)+5).toNat=row+5 := by omega
  apply Meets.of_body (p := 45) (by rfl : program[45]?=some (body 44 43))
  unfold body time
  (focus
    (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
    refine Ends.setToThen (inputBits n+1 : ℕ) ?_ ?_ ?_
    on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hbits] <;> first | omega | (ring_nf; omega)) | omega | (simp [hbits] <;> first | omega | (ring_nf; omega)))
    on_goal -1 => (focus
                    try have := Std.space_le (by assumption)
                    try have := Std.const_le (by assumption)
                    simp [Limits.Addr, abs_le, -abs_mul, hbits] <;> omega)
    try with_unfolding_none refine Ends.skip ?_)
  (focus
    (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
    refine Ends.setToThen (bandSize n : ℕ) ?_ ?_ ?_
    on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hband,hParam17] <;> first | omega | (ring_nf; omega)) | omega | (simp [hband,hParam17] <;> first | omega | (ring_nf; omega)))
    on_goal -1 => (focus
                    try have := Std.space_le (by assumption)
                    try have := Std.const_le (by assumption)
                    simp [Limits.Addr, abs_le, -abs_mul, hband,hParam17] <;> omega)
    try with_unfolding_none refine Ends.skip ?_)
  (focus
    (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
    first | refine Ends.callToThen (LightEncodedColorLayout.meets (d := d+1) (μ := μ) (n := n) (g := bandSize n) (free := free) (by rfl : program[44]?=some (LightEncodedColorLayout.body 9)) (by rfl : program[9]?=some LightSmallDivide.body) hw hn (bandSize_pos n) hEnd hLW (by omega) _ (by omega)) ?_ ?_ ?_ ?_ | refine Ends.callToThen (LightEncodedColorLayout.meets (d := d+1) (μ := μ) (n := n) (g := bandSize n) (free := free) (by rfl : program[44]?=some (LightEncodedColorLayout.body 9)) (by rfl : program[9]?=some LightSmallDivide.body) hw hn (bandSize_pos n) hEnd hLW (by omega)) ?_ ?_ ?_ ?_
    on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] <;> first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega)))
    on_goal -1 => omega
    on_goal -1 => (focus
                    try have := Std.space_le (by assumption)
                    try have := Std.const_le (by assumption)
                    simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
    on_goal -1 => (rintro ptr μ₀ ⟨hptr,heads,keptLayout⟩ <;> try with_unfolding_none refine Ends.skip ?_))
  have hcolor₀ := hcolor.of_kept keptLayout (by simpa only [ColorParameters.fields,List.length_cons,List.length_nil] using hrow)
  obtain ⟨hi,hj,h00,h01,h10,h11⟩ := EncodedColorParameterData.color_reads hcolor₀
  obtain ⟨readA,readAE,readB,readBE,readC,readCE,readRec,readVals⟩ := EncodedColorNormalizedData.heads_read heads
  have hiBound := color.1.1.isLt
  have hjBound := color.1.2.isLt
  have h00Bound := (color.2 (false,false)).isLt
  have h01Bound := (color.2 (false,true)).isLt
  have h10Bound := (color.2 (true,false)).isLt
  have h11Bound := (color.2 (true,true)).isLt
  (focus
    (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
    refine Ends.setToThen (colors free : ℕ) ?_ ?_ ?_
    on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, colors] <;> first | omega | (ring_nf; omega)) | omega | (simp [colors] <;> first | omega | (ring_nf; omega)))
    on_goal -1 => (focus
                    try have := Std.space_le (by assumption)
                    try have := Std.const_le (by assumption)
                    simp [Limits.Addr, abs_le, -abs_mul, colors] <;> omega)
    try with_unfolding_none refine Ends.skip ?_)
  (focus
    (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
    refine Ends.setToThen (class0 free n : ℕ) ?_ ?_ ?_
    on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, class0,colors] <;> first | omega | (ring_nf; omega)) | omega | (simp [class0,colors] <;> first | omega | (ring_nf; omega)))
    on_goal -1 => (focus
                    try have := Std.space_le (by assumption)
                    try have := Std.const_le (by assumption)
                    simp [Limits.Addr, abs_le, -abs_mul, class0,colors] <;> omega)
    try with_unfolding_none refine Ends.skip ?_)
  (focus
    (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
    refine Ends.setToThen (class1 free n : ℕ) ?_ ?_ ?_
    on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, class1,class0,colors] <;> first | omega | (ring_nf; omega)) | omega | (simp [class1,class0,colors] <;> first | omega | (ring_nf; omega)))
    on_goal -1 => (focus
                    try have := Std.space_le (by assumption)
                    try have := Std.const_le (by assumption)
                    simp [Limits.Addr, abs_le, -abs_mul, class1,class0,colors] <;> omega)
    try with_unfolding_none refine Ends.skip ?_)
  (focus
    (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
    refine Ends.setToThen (class2 free n : ℕ) ?_ ?_ ?_
    on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, class2,class1,class0,colors] <;> first | omega | (ring_nf; omega)) | omega | (simp [class2,class1,class0,colors] <;> first | omega | (ring_nf; omega)))
    on_goal -1 => (focus
                    try have := Std.space_le (by assumption)
                    try have := Std.const_le (by assumption)
                    simp [Limits.Addr, abs_le, -abs_mul, class2,class1,class0,colors] <;> omega)
    try with_unfolding_none refine Ends.skip ?_)
  (focus
    (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
    refine Ends.setToThen (av free n : ℕ) ?_ ?_ ?_
    on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, readA] <;> first | omega | (ring_nf; omega)) | omega | (simp [readA] <;> first | omega | (ring_nf; omega)))
    on_goal -1 => (focus
                    try have := Std.space_le (by assumption)
                    try have := Std.const_le (by assumption)
                    simp [Limits.Addr, abs_le, -abs_mul, readA] <;> omega)
    try with_unfolding_none refine Ends.skip ?_)
  (focus
    (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
    refine Ends.setToThen (ae free n : ℕ) ?_ ?_ ?_
    on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, readAE,add1] <;> first | omega | (ring_nf; omega)) | omega | (simp [readAE,add1] <;> first | omega | (ring_nf; omega)))
    on_goal -1 => (focus
                    try have := Std.space_le (by assumption)
                    try have := Std.const_le (by assumption)
                    simp [Limits.Addr, abs_le, -abs_mul, readAE,add1] <;> omega)
    try with_unfolding_none refine Ends.skip ?_)
  (focus
    (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
    refine Ends.setToThen (bv free n : ℕ) ?_ ?_ ?_
    on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, readB,add2] <;> first | omega | (ring_nf; omega)) | omega | (simp [readB,add2] <;> first | omega | (ring_nf; omega)))
    on_goal -1 => (focus
                    try have := Std.space_le (by assumption)
                    try have := Std.const_le (by assumption)
                    simp [Limits.Addr, abs_le, -abs_mul, readB,add2] <;> omega)
    try with_unfolding_none refine Ends.skip ?_)
  (focus
    (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
    refine Ends.setToThen (be free n : ℕ) ?_ ?_ ?_
    on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, readBE,add3] <;> first | omega | (ring_nf; omega)) | omega | (simp [readBE,add3] <;> first | omega | (ring_nf; omega)))
    on_goal -1 => (focus
                    try have := Std.space_le (by assumption)
                    try have := Std.const_le (by assumption)
                    simp [Limits.Addr, abs_le, -abs_mul, readBE,add3] <;> omega)
    try with_unfolding_none refine Ends.skip ?_)
  (focus
    (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
    refine Ends.setToThen (cv free n : ℕ) ?_ ?_ ?_
    on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, readC,add4] <;> first | omega | (ring_nf; omega)) | omega | (simp [readC,add4] <;> first | omega | (ring_nf; omega)))
    on_goal -1 => (focus
                    try have := Std.space_le (by assumption)
                    try have := Std.const_le (by assumption)
                    simp [Limits.Addr, abs_le, -abs_mul, readC,add4] <;> omega)
    try with_unfolding_none refine Ends.skip ?_)
  (focus
    (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
    refine Ends.setToThen (ce free n : ℕ) ?_ ?_ ?_
    on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, readCE,add5] <;> first | omega | (ring_nf; omega)) | omega | (simp [readCE,add5] <;> first | omega | (ring_nf; omega)))
    on_goal -1 => (focus
                    try have := Std.space_le (by assumption)
                    try have := Std.const_le (by assumption)
                    simp [Limits.Addr, abs_le, -abs_mul, readCE,add5] <;> omega)
    try with_unfolding_none refine Ends.skip ?_)
  (focus
    (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
    refine Ends.setToThen (rec free n (bandSize n) : ℕ) ?_ ?_ ?_
    on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, readRec,add6] <;> first | omega | (ring_nf; omega)) | omega | (simp [readRec,add6] <;> first | omega | (ring_nf; omega)))
    on_goal -1 => (focus
                    try have := Std.space_le (by assumption)
                    try have := Std.const_le (by assumption)
                    simp [Limits.Addr, abs_le, -abs_mul, readRec,add6] <;> omega)
    try with_unfolding_none refine Ends.skip ?_)
  (focus
    (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
    refine Ends.setToThen (vals free n (bandSize n) : ℕ) ?_ ?_ ?_
    on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, readVals,add7] <;> first | omega | (ring_nf; omega)) | omega | (simp [readVals,add7] <;> first | omega | (ring_nf; omega)))
    on_goal -1 => (focus
                    try have := Std.space_le (by assumption)
                    try have := Std.const_le (by assumption)
                    simp [Limits.Addr, abs_le, -abs_mul, readVals,add7] <;> omega)
    try with_unfolding_none refine Ends.skip ?_)
  (focus
    (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
    refine Ends.setToThen (tables free n : ℕ) ?_ ?_ ?_
    on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, tables] <;> first | omega | (ring_nf; omega)) | omega | (simp [tables] <;> first | omega | (ring_nf; omega)))
    on_goal -1 => (focus
                    try have := Std.space_le (by assumption)
                    try have := Std.const_le (by assumption)
                    simp [Limits.Addr, abs_le, -abs_mul, tables] <;> omega)
    try with_unfolding_none refine Ends.skip ?_)
  (focus
    (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
    refine Ends.setToThen (color.1.1.val : ℕ) ?_ ?_ ?_
    on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hi] <;> first | omega | (ring_nf; omega)) | omega | (simp [hi] <;> first | omega | (ring_nf; omega)))
    on_goal -1 => (focus
                    try have := Std.space_le (by assumption)
                    try have := Std.const_le (by assumption)
                    simp [Limits.Addr, abs_le, -abs_mul, hi] <;> omega)
    try with_unfolding_none refine Ends.skip ?_)
  (focus
    (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
    refine Ends.setToThen (color.1.2.val : ℕ) ?_ ?_ ?_
    on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hj,hrow1] <;> first | omega | (ring_nf; omega)) | omega | (simp [hj,hrow1] <;> first | omega | (ring_nf; omega)))
    on_goal -1 => (focus
                    try have := Std.space_le (by assumption)
                    try have := Std.const_le (by assumption)
                    simp [Limits.Addr, abs_le, -abs_mul, hj,hrow1] <;> omega)
    try with_unfolding_none refine Ends.skip ?_)
  (focus
    (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
    refine Ends.setToThen ((color.2 (false,false)).val : ℕ) ?_ ?_ ?_
    on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h00,hrow2] <;> first | omega | (ring_nf; omega)) | omega | (simp [h00,hrow2] <;> first | omega | (ring_nf; omega)))
    on_goal -1 => (focus
                    try have := Std.space_le (by assumption)
                    try have := Std.const_le (by assumption)
                    simp [Limits.Addr, abs_le, -abs_mul, h00,hrow2] <;> omega)
    try with_unfolding_none refine Ends.skip ?_)
  (focus
    (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
    refine Ends.setToThen ((color.2 (false,true)).val : ℕ) ?_ ?_ ?_
    on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h01,hrow3] <;> first | omega | (ring_nf; omega)) | omega | (simp [h01,hrow3] <;> first | omega | (ring_nf; omega)))
    on_goal -1 => (focus
                    try have := Std.space_le (by assumption)
                    try have := Std.const_le (by assumption)
                    simp [Limits.Addr, abs_le, -abs_mul, h01,hrow3] <;> omega)
    try with_unfolding_none refine Ends.skip ?_)
  (focus
    (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
    refine Ends.setToThen ((color.2 (true,false)).val : ℕ) ?_ ?_ ?_
    on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h10,hrow4] <;> first | omega | (ring_nf; omega)) | omega | (simp [h10,hrow4] <;> first | omega | (ring_nf; omega)))
    on_goal -1 => (focus
                    try have := Std.space_le (by assumption)
                    try have := Std.const_le (by assumption)
                    simp [Limits.Addr, abs_le, -abs_mul, h10,hrow4] <;> omega)
    try with_unfolding_none refine Ends.skip ?_)
  (focus
    (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
    refine Ends.setToThen ((color.2 (true,true)).val : ℕ) ?_ ?_ ?_
    on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h11,hrow5] <;> first | omega | (ring_nf; omega)) | omega | (simp [h11,hrow5] <;> first | omega | (ring_nf; omega)))
    on_goal -1 => (focus
                    try have := Std.space_le (by assumption)
                    try have := Std.const_le (by assumption)
                    simp [Limits.Addr, abs_le, -abs_mul, h11,hrow5] <;> omega)
    try with_unfolding_none refine Ends.skip ?_)
  have hread₀ := hread.of_kept keptLayout (by simpa only [List.length_ofFn] using hsrc)
  have hColor := (LightBandRawAColor.program_meets (d := d+1) (μ := μ₀)
    (colors := colors free) (dst0 := class0 free n) (dst1 := class1 free n) (dst2 := class2 free n)
    (av := av free n) (ae := ae free n) (bv := bv free n) (be := be free n) (cv := cv free n) (ce := ce free n)
    (work := tables free n) (rec := rec free n (bandSize n)) (vals := vals free n (bandSize n))
    color x hw (LightColorParametersCosts.width_sufficient n) (bandSize_pos n)
    (by unfold colors; omega) le_rfl le_rfl le_rfl le_rfl le_rfl le_rfl le_rfl le_rfl le_rfl le_rfl
    le_rfl le_rfl hColorSpace hCW (by omega) hread₀ hbound).append [LightEncodedColorLayout.body 9,body 44 43]
  (focus
    (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
    first | refine Ends.callToThen (hColor _ (by omega)) ?_ ?_ ?_ ?_ | refine Ends.callToThen (hColor) ?_ ?_ ?_ ?_
    on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] <;> first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega)))
    on_goal -1 => omega
    on_goal -1 => (focus
                    try have := Std.space_le (by assumption)
                    try have := Std.const_le (by assumption)
                    simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
    on_goal -1 => (rintro rA ν₁ ⟨output,keptColor⟩ <;> try with_unfolding_none refine Ends.skip ?_))
  obtain ⟨A,hsA,B,hsB,C,hsC,normalized⟩ := SourceFiniteData.Normalized.of_output output
  have ha := length_classList_le color x 0 1
  have hb := length_classList_le color x 1 1
  have hc := length_classList_le color x 2 (-1)
  have hnA := normalized.2.1.2.1.trans ha
  have hnB := normalized.2.2.1.2.1.trans hb
  have hnC := normalized.2.2.2.1.2.1.trans hc
  have hlen := incidences_length_le (hsA := hsA) (hsB := hsB) (hsC := hsC) hnA hnB hnC
  have hrA : rA=((incidences n A B C hsA hsB hsC).length : ℤ) := by
    simpa only [incidences,BandRawA.values_length] using normalized.1
  have hlenWord : ((incidences n A B C hsA hsB hsC).length : ℤ) ≤ lim.word :=
    (Int.ofNat_le.mpr ((hlen.trans hcap).trans (by omega))).trans hw
  have hheads₁ := heads.of_kept keptColor (by simp [normalizedHeads,colors])
  (focus
    (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
    refine Ends.storeToThen (normalizedEnd free n (bandSize n)) ((incidences n A B C hsA hsB hsC).length : ℕ) ?_ ?_ ?_
    on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hrA,hptr] <;> first | omega | (ring_nf; omega)) | omega | (simp [hrA,hptr] <;> first | omega | (ring_nf; omega)))
    on_goal -1 => (focus
                    try have := Std.space_le (by assumption)
                    try have := Std.const_le (by assumption)
                    simp [Limits.Addr, abs_le, -abs_mul, hrA,hptr] <;> omega)
    try with_unfolding_none refine Ends.skip ?_)
  (focus
    (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
    refine Ends.setToThen (normalizedEnd free n (bandSize n) : ℕ) ?_ ?_ ?_
    on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hptr] <;> first | omega | (ring_nf; omega)) | omega | (simp [hptr] <;> first | omega | (ring_nf; omega)))
    on_goal -1 => (focus
                    try have := Std.space_le (by assumption)
                    try have := Std.const_le (by assumption)
                    simp [Limits.Addr, abs_le, -abs_mul, hptr] <;> omega)
    try with_unfolding_none refine Ends.skip ?_)
  have keptCount : Kept ν₁ (Function.update ν₁ (normalizedEnd free n (bandSize n))
      ((incidences n A B C hsA hsB hsC).length : ℤ)) (normalizedEnd free n (bandSize n)) := by
    intro i hi
    rw [Function.update_of_ne (by omega)]
  have hNormalized := normalized.keep keptCount ha hb hc hav hae hbv hbe hcv hce htables hrecords le_rfl
  rw [hrA] at hNormalized
  refine ⟨rfl,⟨?_,A,hsA,B,hsB,C,hsC,?_,hNormalized⟩,?_⟩
  · exact hheads₁.of_kept keptCount (by
      simpa only [normalizedHeads,List.length_cons,List.length_nil] using hfree)
  · simp
  · intro i hi
    exact (keptCount i (by omega)).trans ((keptColor i (by unfold colors; omega)).trans (keptLayout i hi))

end ThreeSum.LightEncodedColorNormalize
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/


