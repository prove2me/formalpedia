-- Prove2me | Definitions.hex_c3.hex_66.Def_ThreeSumFull18fix4r
-- name    : ThreeSumFull18fix4r
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-11T04:19:40.776949+00:00
-- url     : https://prove2.me/theorems/c3662abe-2cff-5e6a-9109-5196ce91ff6d
-- title:
--   ThreeSumFull18fix4r
-- statement:
--   ThreeSumFull18fix4r is the next chunk in the ThreeSum development, following the published ThreeSumFull17fix4r chunk. It continues the argument, importing only the published predecessor chunk, with no prelude or macro registration.

import Definitions.hex_96.hex_a2.Def_ThreeSumFull17fix4r
import Mathlib

set_option autoImplicit false

section
/-! unit: Submission.ThreeSum.ReportingHostPairSegments (from Submission/Submission/ThreeSum/ReportingHostPairSegments.lean) -/

/-! # The constructed local pair arrays are aligned segments in one exact record order -/

namespace ThreeSum.ReportingHostPairSegments

open Light ThreeSum.SubsetAddress ReportingHostPairEnumeration

set_option linter.unusedSimpArgs false

variable {α β : Type*}

theorem seg_flatMap_uniform {μ : ℕ → ℤ} {dst n : ℕ} (xs : List α) (f : α → List ℤ)
    (hlen : ∀ x ∈ xs, (f x).length = n)
    (hout : ∀ i (hi : i < xs.length), ∀ j (hj : j < n),
      μ (dst+i*n+j) = (f xs[i])[j]'(by rw [hlen _ (List.getElem_mem hi)]; exact hj)) :
    Seg μ dst (xs.flatMap f) := by
  induction xs generalizing dst with
  | nil => simp [Seg,SegN]
  | cons x xs ih =>
    rw [List.flatMap_cons]
    apply seg_append.mpr
    constructor
    · intro j hj
      have hn : j < n := by rw [← hlen x (by simp)]; exact hj
      have hh := hout 0 (by simp) j hn
      simp only [Nat.zero_mul,Nat.add_zero] at hh
      change μ (dst+j) = (f x)[j] at hh
      exact hh
    · rw [hlen x (by simp)]
      apply ih (by intro a ha; exact hlen a (by simp [ha]))
      intro i hi j hj
      have hh := hout (i+1) (by simpa using hi) j hj
      simpa only [List.getElem_cons_succ,Nat.add_mul,Nat.one_mul,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]
        using hh

def leftMasks (L h : ℕ) : List ℤ := (pairs L h).map fun p => (subsetMask p.1 : ℤ)
def rightMasks (L h : ℕ) : List ℤ := (pairs L h).map fun p => (subsetMask p.2 : ℤ)

@[simp] theorem leftMasks_length (L h : ℕ) : (leftMasks L h).length = L.choose (2*h)*(2*h).choose h := by
  simp [leftMasks,pairs_length]

@[simp] theorem rightMasks_length (L h : ℕ) : (rightMasks L h).length = L.choose (2*h)*(2*h).choose h := by
  simp [rightMasks,pairs_length]

theorem leftMasks_bounded (L h : ℕ) : ∀ x ∈ leftMasks L h, |x| ≤ ((2^L : ℕ) : ℤ) := by
  intro x hx
  obtain ⟨p,_,rfl⟩ := List.mem_map.mp hx
  rw [Int.abs_natCast]
  exact Int.ofNat_le.mpr (Nat.le_of_lt (subsetMask_isMask p.1).1)

theorem rightMasks_bounded (L h : ℕ) : ∀ x ∈ rightMasks L h, |x| ≤ ((2^L : ℕ) : ℤ) := by
  intro x hx
  obtain ⟨p,_,rfl⟩ := List.mem_map.mp hx
  rw [Int.abs_natCast]
  exact Int.ofNat_le.mpr (Nat.le_of_lt (subsetMask_isMask p.2).1)

theorem leftMasks_of_rows {μ : ℕ → ℤ} {L h dst : ℕ}
    (hout : ∀ i < L.choose h, ∀ j < (L-h).choose h,
      μ (dst+i*(L-h).choose h+j) = (subsetMask (leftAt L h i) : ℤ)) :
    Seg μ dst (leftMasks L h) := by
  unfold leftMasks pairs
  rw [List.map_flatMap]
  simp only [List.map_map,Function.comp_def]
  apply seg_flatMap_uniform (n := (L-h).choose h) (lefts L h)
    (fun S => (rights S h).map (fun _ => (subsetMask S : ℤ)))
    (by intro S hS; simpa using rights_length S ((lefts_mem S).mp hS))
  intro i hi j hj
  have hin : i < L.choose h := by simpa using hi
  have hh := hout i hin j hj
  simpa only [List.getElem_map,leftAt_eq_get hin] using hh

theorem rightMasks_of_rows {μ : ℕ → ℤ} {L h dst : ℕ}
    (hout : ∀ i < L.choose h, ∀ j < (L-h).choose h,
      μ (dst+i*(L-h).choose h+j) = (subsetMask (rightAt L h i j) : ℤ)) :
    Seg μ dst (rightMasks L h) := by
  unfold rightMasks pairs
  rw [List.map_flatMap]
  simp only [List.map_map,Function.comp_def]
  apply seg_flatMap_uniform (n := (L-h).choose h) (lefts L h)
    (fun S => (rights S h).map (fun R => (subsetMask R : ℤ)))
    (by intro S hS; simpa using rights_length S ((lefts_mem S).mp hS))
  intro i hi j hj
  have hin : i < L.choose h := by simpa using hi
  have hh := hout i hin j hj
  simpa only [List.getElem_map,rightAt_eq_get hin hj,leftAt_eq_get hin] using hh

theorem program_meets {lim : Limits} {μ : ℕ → ℤ} {L h srcS dstL dstR work d : ℕ}
    (hw : (lim.space : ℤ) ≤ lim.word) (hh : 2*h ≤ L)
    (hS : srcS+L.choose h ≤ dstL)
    (hL : dstL+L.choose h*(L-h).choose h ≤ dstR)
    (hR : dstR+L.choose h*(L-h).choose h ≤ work)
    (hspace : work+2*L+2 ≤ lim.space)
    (hword : ((2^(L+1) : ℕ) : ℤ) ≤ lim.word)
    (hd : d+L+3 ≤ lim.depth) :
    Meets lim LightReportingPairRows.program 7 d [L,h,srcS,dstL,dstR,work]
      μ (LightReportingPairRows.time L h)
      (fun r μ' => r = (L.choose (2*h)*(2*h).choose h : ℤ) ∧
        Seg μ' dstL (leftMasks L h) ∧ Seg μ' dstR (rightMasks L h) ∧ Kept μ μ' srcS) := by
  apply (LightReportingPairRows.program_meets hw hh hS hL hR hspace hword hd).mono le_rfl
  rintro r μ' ⟨hr,_,hout,hkeep⟩
  exact ⟨hr,leftMasks_of_rows (by intro i hi j hj; exact (hout i hi j hj).1),
    rightMasks_of_rows (by intro i hi j hj; exact (hout i hi j hj).2),hkeep⟩

end ThreeSum.ReportingHostPairSegments
end

section
/-! unit: Submission.ThreeSum.LightReportingPrefixArrays (from Submission/Submission/ThreeSum/LightReportingPrefixArrays.lean) -/

/-!
# Constructing both complete prefix-mask product arrays in the same record order

The local pair arrays are built directly, then the verified positional-key
host is used twice with radix 2^L. Both results share the literal tuple order,
including separate entries for pairs with equal left or right projections.
-/

namespace ThreeSum.LightReportingPrefixArrays

open Light ThreeSum.SubsetAddress ThreeSum.LightPascal ThreeSum.LightSubsetAddress
open ReportingHostPairEnumeration ReportingHostPairSegments

set_option maxHeartbeats 1200000
set_option maxRecDepth 8000

variable {lim : Limits}

def localCount (L h : ℕ) : ℕ := L.choose (2*h)*(2*h).choose h

def body (pPairs pPowers pKeys : ℕ) : Stmt :=
  (Stmt.seq (
  .call pPairs [v 0,v 1,v 3,v 4,v 5,v 8] 9 ) (Stmt.seq (
  .call pPowers [v 8,(Expr.op Op.add (v 0 ) ( k 1)),k 2] 10 ) (Stmt.seq (
  .set 11 (M ((Expr.op Op.add (v 8 ) ( v 0)))) ) (Stmt.seq (
  .call pKeys [v 4,v 9,v 2,v 11,v 6] 12 ) (Stmt.seq (
  .call pKeys [v 5,v 9,v 2,v 11,v 7] 13 ) (
  .set 0 (v 12)
))))))

def program : Program := LightReportingPairRows.program ++
  [LightRadixKeys.body 8 9,LightRadixRows.body 6,body 7 2 8]

def time (L h k : ℕ) : ℕ :=
  LightReportingPairRows.time L h+powTableTime (L+1)+2*LightRadixKeys.time (localCount L h) k+250

theorem program_meets {μ : ℕ → ℤ} {L h k srcS pairL pairR stageL stageR work d : ℕ}
    (hw : (lim.space : ℤ) ≤ lim.word) (hh : 2*h ≤ L)
    (hS : srcS+L.choose h ≤ pairL)
    (hL : pairL+localCount L h ≤ pairR) (hR : pairR+localCount L h ≤ stageL)
    (hstageL : LightRadixKeys.space stageL (localCount L h) k ≤ stageR)
    (hstageR : LightRadixKeys.space stageR (localCount L h) k ≤ work)
    (hspace : work+2*L+2 ≤ lim.space)
    (hpowWord : ((2^(L+1) : ℕ) : ℤ) ≤ lim.word)
    (hkeysWord : (LightRadixKeys.word (2^L) (2^L) k : ℤ) ≤ lim.word)
    (hd : d+L+k+4 ≤ lim.depth) :
    Meets lim program 10 d [L,h,k,srcS,pairL,pairR,stageL,stageR,work] μ (time L h k)
      (fun r μ' =>
        r = (stageL+LightRadixKeys.offset (localCount L h) k : ℕ) ∧
        μ' (stageL+LightRadixKeys.offset (localCount L h) k) = ((localCount L h)^k : ℕ) ∧
        μ' (stageR+LightRadixKeys.offset (localCount L h) k) = ((localCount L h)^k : ℕ) ∧
        Seg μ' (stageL+LightRadixKeys.offset (localCount L h) k+1)
          (RadixKeyLists.values ((2^L : ℕ) : ℤ) (leftMasks L h) k) ∧
        Seg μ' (stageR+LightRadixKeys.offset (localCount L h) k+1)
          (RadixKeyLists.values ((2^L : ℕ) : ℤ) (rightMasks L h) k) ∧
        Kept μ μ' srcS) := by
  have hpos : 0 < localCount L h := Nat.mul_pos (Nat.choose_pos hh) (Nat.choose_pos (by omega))
  have hleftLen : (leftMasks L h).length = localCount L h := leftMasks_length L h
  have hrightLen : (rightMasks L h).length = localCount L h := rightMasks_length L h
  have hstageOrder : stageL ≤ stageR := by unfold LightRadixKeys.space at hstageL; omega
  have hworkOrder : stageR ≤ work := by unfold LightRadixKeys.space at hstageR; omega
  have hpowBound : ∀ j ≤ L+1, ((2^j : ℕ) : ℤ) ≤ lim.word := by
    intro j hj
    exact (Int.ofNat_le.mpr (Nat.pow_le_pow_right (by decide) hj)).trans hpowWord
  have hpairProd : L.choose h*(L-h).choose h = localCount L h := LayerCounts.vertex_degree_identity L h
  apply Meets.of_body (p := 10) (by rfl : program[10]? = some (body 7 2 8))
  unfold body time
  have hp := (ReportingHostPairSegments.program_meets (d := d+1) (μ := μ)
    (L := L) (h := h) (srcS := srcS) (dstL := pairL) (dstR := pairR) (work := work)
    hw hh hS (by simpa only [hpairProd] using hL) (by rw [hpairProd]; omega) hspace hpowWord (by omega)).append
      [LightRadixKeys.body 8 9,LightRadixRows.body 6,body 7 2 8]
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      first
        | refine Ends.callToThen (hp _ (by omega)) ?_ ?_ ?_ ?_
        | refine Ends.callToThen hp ?_ ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, LightReportingPairRows.time, LightRadixKeys.time, powTableTime, ]; first | omega | (ring_nf; omega)) | omega | (simp [LightReportingPairRows.time, LightRadixKeys.time, powTableTime] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => omega
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, LightReportingPairRows.time, LightRadixKeys.time, powTableTime] <;> omega)
      on_goal -1 => (rintro count μ₁ ⟨hcount,hleft,hright,hkeepPair⟩; try with_unfolding_none refine Ends.skip ?_))
  have hcount' : count = (localCount L h : ℤ) := hcount
  have hpow := powTable_meets (P := program) (p := 2) (d := d+1) (μ := μ₁)
    (dst := work) (L := L+1) (b := 2) rfl hw (by omega) hpowBound
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      first
        | refine Ends.callToThen (hpow _ (by omega)) ?_ ?_ ?_ ?_
        | refine Ends.callToThen hpow ?_ ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, LightReportingPairRows.time, LightRadixKeys.time, powTableTime, ]; first | omega | (ring_nf; omega)) | omega | (simp [LightReportingPairRows.time, LightRadixKeys.time, powTableTime] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => omega
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, LightReportingPairRows.time, LightRadixKeys.time, powTableTime] <;> omega)
      on_goal -1 => (rintro powRet μ₂ ⟨hpowers,hkeepPowers⟩; try with_unfolding_none refine Ends.skip ?_))
  have hreadPow := powers_of_segment hpowers L le_rfl
  have hreadPowNat : μ₂ (work+L) = ((2^L : ℕ) : ℤ) := by simpa using hreadPow
  have hradix := hpowBound L (by omega)
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.setToThen (2^L : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hreadPow, hreadPowNat, LightReportingPairRows.time, LightRadixKeys.time, powTableTime, ]; first | omega | (ring_nf; omega)) | omega | (simp [hreadPow, hreadPowNat, LightReportingPairRows.time, LightRadixKeys.time, powTableTime] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, hreadPow, hreadPowNat, LightReportingPairRows.time, LightRadixKeys.time, powTableTime] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
  have hleft₂ : Seg μ₂ pairL (leftMasks L h) := by
    intro i hi
    rw [hkeepPowers _ (Or.inl (by rw [hleftLen] at hi; omega))]
    exact hleft i hi
  have hright₂ : Seg μ₂ pairR (rightMasks L h) := by
    intro i hi
    rw [hkeepPowers _ (Or.inl (by rw [hrightLen] at hi; omega))]
    exact hright i hi
  have hl := LightRadixKeys.meets (P := program) (pMain := 8) (pRows := 9) (pAffine := 6)
    (src := pairL) (dst := stageL) (p := 2^L) (U := 2^L) rfl rfl rfl
    (leftMasks L h) hw (by rw [hleftLen]; omega) (by rw [hleftLen]; exact hpos)
    (leftMasks_bounded L h) k (d+1) μ₂
    (by rw [hleftLen]; exact hstageL.trans (by omega)) hkeysWord (by omega) hleft₂
  simp only [hleftLen] at hl
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      first
        | refine Ends.callToThen (hl _ (by omega)) ?_ ?_ ?_ ?_
        | refine Ends.callToThen hl ?_ ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hcount', LightReportingPairRows.time, LightRadixKeys.time, powTableTime, ]; first | omega | (ring_nf; omega)) | omega | (simp [hcount', LightReportingPairRows.time, LightRadixKeys.time, powTableTime] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => omega
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, hcount', LightReportingPairRows.time, LightRadixKeys.time, powTableTime] <;> omega)
      on_goal -1 => (rintro leftHead μ₃ ⟨hleftHead,hleftHeader,hleftArray,hkeepLeft⟩; try with_unfolding_none refine Ends.skip ?_))
  have hright₃ : Seg μ₃ pairR (rightMasks L h) := by
    intro i hi
    rw [hkeepLeft _ (by rw [hrightLen] at hi; omega)]
    exact hright₂ i hi
  have hr := LightRadixKeys.meets (P := program) (pMain := 8) (pRows := 9) (pAffine := 6)
    (src := pairR) (dst := stageR) (p := 2^L) (U := 2^L) rfl rfl rfl
    (rightMasks L h) hw (by rw [hrightLen]; omega) (by rw [hrightLen]; exact hpos)
    (rightMasks_bounded L h) k (d+1) μ₃
    (by rw [hrightLen]; exact hstageR.trans (by omega)) hkeysWord (by omega) hright₃
  simp only [hrightLen] at hr
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      first
        | refine Ends.callToThen (hr _ (by omega)) ?_ ?_ ?_ ?_
        | refine Ends.callToThen hr ?_ ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hcount', LightReportingPairRows.time, LightRadixKeys.time, powTableTime, ]; first | omega | (ring_nf; omega)) | omega | (simp [hcount', LightReportingPairRows.time, LightRadixKeys.time, powTableTime] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => omega
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, hcount', LightReportingPairRows.time, LightRadixKeys.time, powTableTime] <;> omega)
      on_goal -1 => (rintro rightHead μ₄ ⟨hrightHead,hrightHeader,hrightArray,hkeepRight⟩; try with_unfolding_none refine Ends.skip ?_))
  have hleftBound : stageL+LightRadixKeys.offset (localCount L h) k+1+(localCount L h)^k ≤ stageR := hstageL
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.setToThen (stageL+LightRadixKeys.offset (localCount L h) k : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hleftHead, LightReportingPairRows.time, LightRadixKeys.time, powTableTime, ]; first | omega | (ring_nf; omega)) | omega | (simp [hleftHead, LightReportingPairRows.time, LightRadixKeys.time, powTableTime] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, hleftHead, LightReportingPairRows.time, LightRadixKeys.time, powTableTime] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
  refine ⟨by simp,?_,hrightHeader,?_,hrightArray,?_⟩
  · change μ₄ (stageL+LightRadixKeys.offset (localCount L h) k) = _
    rw [hkeepRight _ (by omega)]
    exact hleftHeader
  · intro i hi
    change μ₄ (stageL+LightRadixKeys.offset (localCount L h) k+1+i) = _
    rw [hkeepRight _ (by simp only [RadixKeyLists.values_length,hleftLen] at hi; omega)]
    exact hleftArray i hi
  · intro i hi
    exact (hkeepRight i (by omega)).trans ((hkeepLeft i (by omega)).trans
      ((hkeepPowers i (Or.inl (by omega))).trans (hkeepPair i hi)))

theorem time_bound {L h k : ℕ} (hh : 2*h ≤ L) :
    time L h k ≤ 5000*(L+1)^2*(localCount L h+1)+
      600*(k+1)*((localCount L h)^k+1)+300 := by
  have hp := LightReportingPairRows.time_bound hh
  have hk := LightRadixKeys.time_bound (localCount L h) k
    (Nat.one_le_of_lt (Nat.mul_pos (Nat.choose_pos hh) (Nat.choose_pos (by omega))))
  unfold time powTableTime
  change LightReportingPairRows.time L h ≤ 4000*(L+1)^2*(localCount L h+1) at hp
  nlinarith

end ThreeSum.LightReportingPrefixArrays
end

section
/-! unit: Submission.ThreeSum.ReportingHostPrefixMasks (from Submission/Submission/ThreeSum/ReportingHostPrefixMasks.lean) -/

/-!
# Positional products are the physical masks of the complete shared prefix catalog

Both left and right products use one common tuple list. Every original valid
prefix has a key in that list, and the tuple encodes exactly its original
row-major global masks.
-/

namespace ThreeSum.ReportingHostPrefixMasks

open Finset ThreeSum.SubsetAddress BlockRows BlockIndex BlockIndexedQuery BlockMaskLayout
open BlockForced
open ReportingHostPrefixCatalog ReportingHostPairEnumeration
open scoped BigOperators

set_option maxHeartbeats 500000

variable {α : Type*}

theorem positionalHash_ofFn (p : ℤ) (raw : α → ℤ) {k : ℕ} (f : Fin k → α) :
    Radix.positionalHash p raw (List.ofFn f) = ∑ i : Fin k, p^i.val*raw (f i) := by
  induction k with
  | zero => simp [Radix.positionalHash]
  | succ k ih =>
    rw [List.ofFn_succ,Radix.positionalHash,ih,Fin.sum_univ_succ]
    simp only [Fin.val_zero,pow_zero,one_mul,Fin.val_succ,pow_succ]
    rw [Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro i hi
    ring

theorem mask_rows_ofFin {J L k : ℕ} (hk : k ≤ J) (u : Fin k → Finset (Fin L)) :
    subsetMask (leftPrefix k (fun i : Fin J => if hi : i.val < k then u ⟨i.val,hi⟩ else ∅)) =
      ∑ i : Fin k, 2^(i.val*L)*subsetMask (u i) := by
  rw [leftPrefix,prefixLeft,mask_join]
  refine Finset.sum_bij (fun i hi => (⟨i.val,mem_prefixIndices.mp hi⟩ : Fin k)) ?_ ?_ ?_ ?_
  · intro i hi
    exact Finset.mem_univ _
  · intro i hi j hj he
    exact Fin.ext (congrArg (fun a : Fin k => a.val) he)
  · intro i hi
    exact ⟨⟨i.val,i.isLt.trans_le hk⟩,mem_prefixIndices.mpr i.isLt,rfl⟩
  · intro i hi
    simp only [rowMask,dif_pos (mem_prefixIndices.mp hi)]

def tuple {h k : ℕ} (p : Prefix h k) : List (Finset (Fin (512*h)) × Finset (Fin (512*h))) :=
  List.ofFn fun i => (p i).val

theorem tuple_length {h k : ℕ} (p : Prefix h k) : (tuple p).length = k := by simp [tuple]

theorem leftSet_mask {h J k : ℕ} (hk : k ≤ J) (p : Prefix h k) :
    subsetMask (leftSet (J := J) p) = ∑ i : Fin k, 2^(i.val*(512*h))*subsetMask (p i).val.1 := by
  unfold leftSet leftRows
  exact mask_rows_ofFin (J := J) (L := 512*h) (k := k) hk (fun i => (p i).val.1)

theorem rightSet_mask {h J k : ℕ} (hk : k ≤ J) (p : Prefix h k) :
    subsetMask (rightSet (J := J) p) = ∑ i : Fin k, 2^(i.val*(512*h))*subsetMask (p i).val.2 := by
  unfold rightSet rightRows
  exact mask_rows_ofFin (J := J) (L := 512*h) (k := k) hk (fun i => (p i).val.2)

theorem leftHash_eq_mask {h J k : ℕ} (hk : k ≤ J) (p : Prefix h k) :
    Radix.positionalHash ((2^(512*h) : ℕ) : ℤ) (fun q => (subsetMask q.1 : ℤ)) (tuple p) =
      (subsetMask (leftSet (J := J) p) : ℤ) := by
  rw [tuple,positionalHash_ofFn,leftSet_mask hk]
  push_cast
  apply Finset.sum_congr rfl
  intro i hi
  simp only [← pow_mul,Nat.mul_comm]

theorem rightHash_eq_mask {h J k : ℕ} (hk : k ≤ J) (p : Prefix h k) :
    Radix.positionalHash ((2^(512*h) : ℕ) : ℤ) (fun q => (subsetMask q.2 : ℤ)) (tuple p) =
      (subsetMask (rightSet (J := J) p) : ℤ) := by
  rw [tuple,positionalHash_ofFn,rightSet_mask hk]
  push_cast
  apply Finset.sum_congr rfl
  intro i hi
  simp only [← pow_mul,Nat.mul_comm]

theorem tuple_mem {h k : ℕ} (p : Prefix h k) :
    tuple p ∈ RadixKeyLists.tuples (pairs (512*h) h) k := by
  apply (RadixKeyLists.mem_tuples _ _ _).mpr
  refine ⟨tuple_length p,?_⟩
  intro q hq
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hq
  exact (pairs_mem _).mpr (p i).property

theorem tuple_injective {h k : ℕ} : Function.Injective (@tuple h k) := by
  intro p q he
  funext i
  apply Subtype.ext
  have hh := congrArg (fun xs => xs[i.val]?) he
  simpa only [tuple,List.getElem?_ofFn,dif_pos i.isLt,Option.some.injEq] using hh

def ofTuple {h k : ℕ} (xs : List (Finset (Fin (512*h)) × Finset (Fin (512*h))))
    (hlen : xs.length = k) (hmem : ∀ q ∈ xs, q ∈ pairs (512*h) h) : Prefix h k :=
  fun i => ⟨xs[i.val]'(by rw [hlen]; exact i.isLt),
    (pairs_mem _).mp (hmem _ (List.getElem_mem (by rw [hlen]; exact i.isLt)))⟩

theorem tuple_ofTuple {h k : ℕ} (xs : List (Finset (Fin (512*h)) × Finset (Fin (512*h))))
    (hlen : xs.length = k) (hmem : ∀ q ∈ xs, q ∈ pairs (512*h) h) :
    tuple (ofTuple xs hlen hmem) = xs := by
  apply List.ext_getElem
  · simp [tuple,hlen]
  · intro i hi hi'
    simp [tuple,ofTuple]

theorem tuple_mem_iff {h k : ℕ} (xs : List (Finset (Fin (512*h)) × Finset (Fin (512*h)))) :
    xs ∈ RadixKeyLists.tuples (pairs (512*h) h) k ↔ ∃ p : Prefix h k, tuple p = xs := by
  constructor
  · intro hx
    obtain ⟨hlen,hmem⟩ := (RadixKeyLists.mem_tuples _ _ _).mp hx
    exact ⟨ofTuple xs hlen hmem,tuple_ofTuple xs hlen hmem⟩
  · rintro ⟨p,rfl⟩
    exact tuple_mem p

theorem maskPair_injective {h J k : ℕ} (hk : k ≤ J) :
    Function.Injective (fun p : Prefix h k =>
      (subsetMask (leftSet (J := J) p),subsetMask (rightSet (J := J) p))) := by
  intro p q he
  have hL := subsetMask_injective (J*(512*h)) (congrArg Prod.fst he)
  have hR := subsetMask_injective (J*(512*h)) (congrArg Prod.snd he)
  funext i
  apply Subtype.ext
  apply Prod.ext
  · have hh := congrArg (fun S => row (unindexSet S) (⟨i.val,i.isLt.trans_le hk⟩ : Fin J)) hL
    simpa only [leftSet,leftPrefix,unindex_index,prefixLeft,row_join,mem_prefixIndices,
      dif_pos i.isLt,leftRows,i.isLt,ite_true,dite_true] using hh
  · have hh := congrArg (fun S => row (unindexSet S) (⟨i.val,i.isLt.trans_le hk⟩ : Fin J)) hR
    simpa only [rightSet,leftPrefix,unindex_index,prefixLeft,row_join,mem_prefixIndices,
      dif_pos i.isLt,rightRows,i.isLt,ite_true,dite_true] using hh

end ThreeSum.ReportingHostPrefixMasks
end

section
/-! unit: Submission.ThreeSum.ReportingHostPrefixOrder (from Submission/Submission/ThreeSum/ReportingHostPrefixOrder.lean) -/

/-!
# Complete shared prefix records in the physical product-constructor order

The semantic list is obtained from the actual tuple list, without filtering,
reordering, or coalescing equal left/right projections. It connects both
constructed integer arrays to every exact global prefix-mask pair.
-/

namespace ThreeSum.ReportingHostPrefixOrder

open ThreeSum.SubsetAddress ReportingHostPrefixCatalog ReportingHostPairEnumeration
open ReportingHostPrefixMasks ReportingHostPairSegments

set_option maxHeartbeats 600000

/-- The exact record order shared by both physical positional products. -/
def prefixes (h k : ℕ) : List (Prefix h k) :=
  (RadixKeyLists.tuples (pairs (512*h) h) k).attach.map fun t =>
    ofTuple t.val ((RadixKeyLists.mem_tuples _ _ _).mp t.property).1
      ((RadixKeyLists.mem_tuples _ _ _).mp t.property).2

theorem prefixes_length (h k : ℕ) :
    (prefixes h k).length = ((512*h).choose (2*h)*(2*h).choose h)^k := by
  simp only [prefixes,List.length_map,List.length_attach,RadixKeyLists.tuples_length,pairs_length]

theorem prefixes_tuple (h k : ℕ) :
    (prefixes h k).map tuple = RadixKeyLists.tuples (pairs (512*h) h) k := by
  unfold prefixes
  simp only [List.map_map,Function.comp_def,tuple_ofTuple]
  simp

theorem mem_prefixes {h k : ℕ} (p : Prefix h k) : p ∈ prefixes h k := by
  have hm : tuple p ∈ (prefixes h k).map tuple := by
    rw [prefixes_tuple]
    exact tuple_mem p
  obtain ⟨q,hq,he⟩ := List.mem_map.mp hm
  exact (tuple_injective he) ▸ hq

theorem prefixes_nodup (h k : ℕ) : (prefixes h k).Nodup := by
  apply List.Nodup.of_map
  rw [prefixes_tuple]
  exact RadixKeyLists.tuples_nodup _ (pairs_nodup _ _) _

def leftSets (h J k : ℕ) : List (Finset (Fin (J*(512*h)))) :=
  (prefixes h k).map (leftSet (J := J))

def rightSets (h J k : ℕ) : List (Finset (Fin (J*(512*h)))) :=
  (prefixes h k).map (rightSet (J := J))

def preL (h J k i : ℕ) : Finset (Fin (J*(512*h))) := ((leftSets h J k)[i]?).getD ∅
def preR (h J k i : ℕ) : Finset (Fin (J*(512*h))) := ((rightSets h J k)[i]?).getD ∅

theorem left_values {h J k : ℕ} (hk : k ≤ J) :
    RadixKeyLists.values ((2^(512*h) : ℕ) : ℤ) (leftMasks (512*h) h) k =
      (leftSets h J k).map (fun S => (subsetMask S : ℤ)) := by
  rw [leftMasks,RadixKeyLists.values_eq_map,← prefixes_tuple]
  simp only [List.map_map,leftSets,Function.comp_def,leftHash_eq_mask hk]

theorem right_values {h J k : ℕ} (hk : k ≤ J) :
    RadixKeyLists.values ((2^(512*h) : ℕ) : ℤ) (rightMasks (512*h) h) k =
      (rightSets h J k).map (fun S => (subsetMask S : ℤ)) := by
  rw [rightMasks,RadixKeyLists.values_eq_map,← prefixes_tuple]
  simp only [List.map_map,rightSets,Function.comp_def,rightHash_eq_mask hk]

theorem preL_get {h J k i : ℕ} (hi : i < (prefixes h k).length) :
    preL h J k i = leftSet (J := J) (prefixes h k)[i] := by
  simp only [preL,leftSets,List.getElem?_map,List.getElem?_eq_getElem hi,Option.map_some,
    Option.getD_some]

theorem preR_get {h J k i : ℕ} (hi : i < (prefixes h k).length) :
    preR h J k i = rightSet (J := J) (prefixes h k)[i] := by
  simp only [preR,rightSets,List.getElem?_map,List.getElem?_eq_getElem hi,Option.map_some,
    Option.getD_some]

theorem preL_card {h J k i : ℕ} (hk : k ≤ J) (hi : i < (prefixes h k).length) :
    (preL h J k i).card = k*h := by rw [preL_get hi]; exact leftSet_card hk _

theorem preR_card {h J k i : ℕ} (hk : k ≤ J) (hi : i < (prefixes h k).length) :
    (preR h J k i).card = k*h := by rw [preR_get hi]; exact rightSet_card hk _

theorem exists_index {h J k : ℕ} (p : Prefix h k) :
    ∃ i < (prefixes h k).length, preL h J k i = leftSet (J := J) p ∧
      preR h J k i = rightSet (J := J) p := by
  obtain ⟨i,hi,he⟩ := List.mem_iff_getElem.mp (mem_prefixes p)
  exact ⟨i,hi,by rw [preL_get hi,he],by rw [preR_get hi,he]⟩

theorem maskPair_unique {h J k i j : ℕ} (hk : k ≤ J)
    (hi : i < (prefixes h k).length) (hj : j < (prefixes h k).length)
    (hL : subsetMask (preL h J k i) = subsetMask (preL h J k j))
    (hR : subsetMask (preR h J k i) = subsetMask (preR h J k j)) : i=j := by
  rw [preL_get hi,preL_get hj] at hL
  rw [preR_get hi,preR_get hj] at hR
  have he := maskPair_injective hk (Prod.ext hL hR)
  exact (prefixes_nodup h k).getElem_inj_iff.mp he

end ThreeSum.ReportingHostPrefixOrder
end

section
/-! unit: Submission.ThreeSum.ReportingHostQueryBounds (from Submission/Submission/ThreeSum/ReportingHostQueryBounds.lean) -/

/-! # Output bounds and stored-table preservation for actual query batching -/

namespace ThreeSum.ReportingHostQueryBounds

open Light Finset ThreeSum.SubsetAddress
open scoped BigOperators

def value {W : ℕ} (f g : Finset (Fin W) → ℤ) (stage : ℕ)
    (preL preR Q : Finset (Fin W)) : ℤ :=
  Subset.mobius (fun S => SubsetStages.stageValue f stage (preL ∪ S)*
    SubsetStages.stageValue g stage (preR ∪ S)) Q

theorem abs_value_le {W cut stage B D : ℕ} (f g : Finset (Fin W) → ℤ)
    (preL preR Q : Finset (Fin W)) (hstage : stage ≤ W)
    (hL : (preL ∪ Q).card ≤ cut) (hR : (preR ∪ Q).card ≤ cut)
    (hf : ∀ S, S.card ≤ cut → |f S| ≤ B)
    (hg : ∀ S, S.card ≤ cut → |g S| ≤ D) :
    |value f g stage preL preR Q| ≤ ((2^W*((2^stage*B)*(2^stage*D)) : ℕ) : ℤ) := by
  unfold value
  rw [SignedLeaf.mobius_eq_signed_sum,abs_mul,abs_neg_one_pow,one_mul]
  have hc : Q.card ≤ W := by simpa using Finset.card_le_univ Q
  calc
    _ ≤ ∑ S ∈ Q.powerset, |SignedLeaf.value f g stage preL preR S| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _S ∈ Q.powerset, (((2^stage*B)*(2^stage*D) : ℕ) : ℤ) := by
      apply Finset.sum_le_sum
      intro S hS
      have hs := Finset.mem_powerset.mp hS
      exact SignedLeaf.abs_value_le f g stage preL preR S hstage
        ((Finset.card_le_card (Finset.union_subset_union (le_refl preL) hs)).trans hL)
        ((Finset.card_le_card (Finset.union_subset_union (le_refl preR) hs)).trans hR) hf hg
    _ = ((2^Q.card*((2^stage*B)*(2^stage*D)) : ℕ) : ℤ) := by simp [Nat.cast_mul]
    _ ≤ _ := by
      exact_mod_cast (Nat.mul_le_mul_right ((2^stage*B)*(2^stage*D))
        (Nat.pow_le_pow_right (by decide : 1 ≤ (2 : ℕ)) hc))

theorem abs_value_le_word {W cut stage t B D : ℕ} {lim : Limits}
    (f g : Finset (Fin W) → ℤ) (preL preR Q : Finset (Fin W)) (hstage : stage ≤ W)
    (hL : (preL ∪ Q).card ≤ cut) (hR : (preR ∪ Q).card ≤ cut)
    (hf : ∀ S, S.card ≤ cut → |f S| ≤ B)
    (hg : ∀ S, S.card ≤ cut → |g S| ≤ D)
    (hw : (LightSparseQuery.magnitudeBound W stage Q.card t B D : ℤ) ≤ lim.word) :
    |value f g stage preL preR Q| ≤ lim.word := by
  have hbase := abs_value_le f g preL preR Q hstage hL hR hf hg
  have hm : 2^W*((2^stage*B)*(2^stage*D)) ≤ LightSparseQuery.magnitudeBound W stage Q.card t B D :=
    Nat.le_mul_of_pos_left _ (by omega)
  have hmInt : ((2^W*((2^stage*B)*(2^stage*D)) : ℕ) : ℤ) ≤
      (LightSparseQuery.magnitudeBound W stage Q.card t B D : ℤ) := by exact_mod_cast hm
  exact hbase.trans (hmInt.trans hw)

theorem boxStored_of_on {W cut base : ℕ} {μ μ' : ℕ → ℤ} {f : Finset (Fin W) → ℤ}
    (h : LightBoxStages.StoredThrough μ base cut f W)
    (hkeep : ∀ i, base ≤ i → i < base+(W+1)*downsetCap W cut → μ' i = μ i) :
    LightBoxStages.StoredThrough μ' base cut f W := by
  intro j hj S hS
  have hr := subsetRank_lt hS
  have hm := Nat.mul_le_mul_right (downsetCap W cut) (Nat.succ_le_succ hj)
  simp only [Nat.succ_mul] at hm
  have he := hkeep (base+j*downsetCap W cut+subsetRank S) (by omega) (by
    simp only [Nat.succ_mul]
    omega)
  exact he.trans (h j hj S hS)

end ThreeSum.ReportingHostQueryBounds
end

section
/-! unit: Submission.ThreeSum.LightReportingSuffixCatalog (from Submission/Submission/ThreeSum/LightReportingSuffixCatalog.lean) -/

/-!
# Actual construction of a contiguous suffix-box catalog

Each input record is a physical pair of global prefix masks. The host invokes
complete suffix-local setup for every record, writes the corresponding table
pointer, and retains every previous table. The table stride is the exact
local-width storage size; the following setup host computes it explicitly.
-/

namespace ThreeSum.LightReportingSuffixCatalog

open Light ThreeSum.SubsetAddress ThreeSum.LightPascal ThreeSum.LightSubsetAddress
open ReportingHostSuffix ReportingHostQueryBounds

set_option maxHeartbeats 1800000

variable {lim : Limits}

def stride (V cut : ℕ) : ℕ := (V+1)*downsetCap V cut

def roundBody (pSetup : ℕ) : Stmt :=
  (Stmt.seq (
  .set 19 (M ((Expr.op Op.add (v 10 ) ( v 18)))) ) (Stmt.seq (
  .set 20 (M ((Expr.op Op.add (v 11 ) ( v 18)))) ) (Stmt.seq (
  .set 21 ((Expr.op Op.add (v 14 ) ( (Expr.op Op.mul (v 18 ) ( v 15))))) ) (Stmt.seq (
  .call pSetup [v 0,v 1,v 2,v 3,v 4,v 19,v 5,v 20,v 6,v 7,v 8,v 9,v 21,v 16,v 17] 22 ) (
  .store ((Expr.op Op.add (v 13 ) ( v 18))) (v 21)
)))))

def body (pSetup : ℕ) : Stmt := .for 18 (v 12) (roundBody pSetup)

def program : Program := LightReportingSuffixSetup.program ++ [body 29]

def time (W V cut offset n : ℕ) : ℕ := n*(LightReportingSuffixSetup.time W V cut offset+200)+30

def Inv {W V offset : ℕ} (hfit : offset+V ≤ W) (μ : ℕ → ℤ)
    (preL preR : ℕ → Finset (Fin W)) (f g : Finset (Fin W) → ℤ)
    (cut boxCut stage cL cR baseL baseR inL inR n ptrBase boxBase maskBase work j : ℕ)
    (σ : State) : Prop :=
  ∃ (a b addr r : ℤ) (μ' : ℕ → ℤ),
    σ = ⟨frame [W,cut,boxCut,stage,cL,cR,V,offset,baseL,baseR,inL,inR,n,
      ptrBase,boxBase,stride V boxCut,maskBase,work,j,a,b,addr,r],μ'⟩ ∧
    (∀ i < j, μ' (ptrBase+i) = (boxBase+i*stride V boxCut : ℤ)) ∧
    (∀ i < j, LightBoxStages.StoredThrough μ' (boxBase+i*stride V boxCut) boxCut
      (leafWeight hfit f g stage (preL i) (preR i)) V) ∧
    Kept μ μ' ptrBase

theorem program_meets
    {μ : ℕ → ℤ} {W V offset cut boxCut stage cL cR baseL baseR inL inR n ptrBase boxBase maskBase work B D d : ℕ}
    (hfit : offset+V ≤ W) (preL preR : ℕ → Finset (Fin W)) (f g : Finset (Fin W) → ℤ)
    (hw : (lim.space : ℤ) ≤ lim.word) (hcut : cut ≤ W) (hboxCut : boxCut ≤ V) (hstage : stage ≤ W)
    (hdataL : baseL+(W+1)*downsetCap W cut ≤ ptrBase)
    (hdataR : baseR+(W+1)*downsetCap W cut ≤ ptrBase)
    (hinL : inL+n ≤ ptrBase) (hinR : inR+n ≤ ptrBase)
    (hptr : ptrBase+n ≤ boxBase) (hbox : boxBase+n*stride V boxCut ≤ maskBase)
    (hmasks : maskBase+downsetCap V boxCut ≤ work)
    (hspace : work+1+tableSize W+(W+1) ≤ lim.space)
    (hword : (((W+1)*2^(W+1) : ℕ) : ℤ) ≤ lim.word)
    (hvalueWord : ((2^V*((2^stage*B)*(2^stage*D)) : ℕ) : ℤ) ≤ lim.word)
    (hcardL : ∀ i < n, (preL i).card = cL) (hcardR : ∀ i < n, (preR i).card = cR)
    (hpreL : cL+boxCut ≤ cut) (hpreR : cR+boxCut ≤ cut)
    (hf : ∀ S, S.card ≤ cut → |f S| ≤ B) (hg : ∀ S, S.card ≤ cut → |g S| ≤ D)
    (hstoredL : LightZetaStages.StoredThrough μ baseL cut f W)
    (hstoredR : LightZetaStages.StoredThrough μ baseR cut g W)
    (hreadL : ∀ i < n, μ (inL+i) = (subsetMask (preL i) : ℤ))
    (hreadR : ∀ i < n, μ (inR+i) = (subsetMask (preR i) : ℤ))
    (hd : d+W+12 ≤ lim.depth) :
    Meets lim program 30 d
      [W,cut,boxCut,stage,cL,cR,V,offset,baseL,baseR,inL,inR,n,
        ptrBase,boxBase,stride V boxCut,maskBase,work]
      μ (time W V boxCut offset n)
      (fun _ μ' =>
        SegN μ' ptrBase (List.ofFn fun i : Fin n => boxBase+i.val*stride V boxCut) ∧
        (∀ i < n, LightBoxStages.StoredThrough μ' (boxBase+i*stride V boxCut) boxCut
          (leafWeight hfit f g stage (preL i) (preR i)) V) ∧
        LightZetaStages.StoredThrough μ' baseL cut f W ∧
        LightZetaStages.StoredThrough μ' baseR cut g W ∧
        Kept μ μ' ptrBase) := by
  have hmask (S : Finset (Fin W)) : (subsetMask S : ℤ) ≤ lim.word := by
    have hpow : (2^W : ℕ) ≤ (W+1)*2^(W+1) :=
      (Nat.pow_le_pow_right (by decide) (by omega)).trans (Nat.le_mul_of_pos_left _ (by omega))
    have hs := (Nat.le_of_lt (subsetMask_isMask S).1).trans hpow
    exact (by exact_mod_cast hs : (subsetMask S : ℤ) ≤ (((W+1)*2^(W+1) : ℕ) : ℤ)).trans hword
  apply Meets.of_body (p := 30) (by rfl : program[30]? = some (body 29))
  unfold body time
  refine Ends.for (lim := lim) (P := program) (d := d) (i := 18) (hi := v 12) (body := roundBody 29)
    (Inv hfit μ preL preR f g cut boxCut stage cL cR baseL baseR inL inR n ptrBase boxBase maskBase work)
    n (LightReportingSuffixSetup.time W V boxCut offset+160) ?start ?round ?done ?bound (hT := by (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega))))
  case start =>
    refine ⟨0,0,0,0,μ,?_,by simp,by simp,SameOn.refl⟩
    simp [update_frame_setLocal]
    change frame [(W : ℤ),cut,boxCut,stage,cL,cR,V,offset,baseL,baseR,inL,inR,n,
      ptrBase,boxBase,stride V boxCut,maskBase,work,0] =
      frame ([(W : ℤ),cut,boxCut,stage,cL,cR,V,offset,baseL,baseR,inL,inR,n,
        ptrBase,boxBase,stride V boxCut,maskBase,work,0] ++ [0,0,0,0])
    exact (frame_append_zeros _ 4).symm
  case round =>
    rintro j _ hj _ ⟨a,b,addr,r,μ',rfl,hptrs,hboxes,hkeep⟩
    have htable : boxBase+j*stride V boxCut+stride V boxCut ≤ maskBase := by
      have hm := Nat.mul_le_mul_right (stride V boxCut) (show j+1 ≤ n by omega)
      nlinarith
    have hwriteBelow : ptrBase+j < boxBase+j*stride V boxCut := by omega
    have hcl := hcardL j hj
    have hcr := hcardR j hj
    have hlread : μ' (inL+j) = (subsetMask (preL j) : ℤ) :=
      (hkeep _ (by omega)).trans (hreadL j hj)
    have hrread : μ' (inR+j) = (subsetMask (preR j) : ℤ) :=
      (hkeep _ (by omega)).trans (hreadR j hj)
    have hlword := hmask (preL j)
    have hrword := hmask (preR j)
    have hstoredL' := LightSignedLeafBatch.storedThrough_of_on hstoredL
      (by intro i _ hi; exact hkeep i (by omega))
    have hstoredR' := LightSignedLeafBatch.storedThrough_of_on hstoredR
      (by intro i _ hi; exact hkeep i (by omega))
    unfold roundBody
    (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.setToThen (subsetMask (preL j) : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hlread, LightReportingSuffixSetup.time, ]; first | omega | (ring_nf; omega)) | omega | (simp [hlread, LightReportingSuffixSetup.time] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, hlread, LightReportingSuffixSetup.time] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
    (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.setToThen (subsetMask (preR j) : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hrread, LightReportingSuffixSetup.time, ]; first | omega | (ring_nf; omega)) | omega | (simp [hrread, LightReportingSuffixSetup.time] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, hrread, LightReportingSuffixSetup.time] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
    (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.setToThen (boxBase+j*stride V boxCut : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, LightReportingSuffixSetup.time, ]; first | omega | (ring_nf; omega)) | omega | (simp [LightReportingSuffixSetup.time] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, LightReportingSuffixSetup.time] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
    have hcall := (LightReportingSuffixSetup.program_meets (d := d+1) (μ := μ')
      (boxBase := boxBase+j*stride V boxCut) hfit (preL j) (preR j) f g hw hcut hboxCut hstage
      (by omega) (by omega) htable hmasks hspace hword hvalueWord
      (by simpa only [hcl] using hpreL) (by simpa only [hcr] using hpreR)
      hf hg hstoredL' hstoredR' (by omega)).append [body 29]
    rw [hcl,hcr] at hcall
    (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      first
        | refine Ends.callToThen (hcall _ (by omega)) ?_ ?_ ?_ ?_
        | refine Ends.callToThen hcall ?_ ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, LightReportingSuffixSetup.time, ]; first | omega | (ring_nf; omega)) | omega | (simp [LightReportingSuffixSetup.time] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => omega
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, LightReportingSuffixSetup.time] <;> omega)
      on_goal -1 => (rintro result ν ⟨hnew,hLs,hRs,hkeepCall⟩; try with_unfolding_none refine Ends.skip ?_))
    (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.storeToThen (ptrBase+j) (boxBase+j*stride V boxCut : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, LightReportingSuffixSetup.time, ]; first | omega | (ring_nf; omega)) | omega | (simp [LightReportingSuffixSetup.time] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, LightReportingSuffixSetup.time] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
    refine ⟨by simp,(subsetMask (preL j) : ℤ),(subsetMask (preR j) : ℤ),
      (boxBase+j*stride V boxCut : ℤ),result,
      Function.update ν (ptrBase+j) (boxBase+j*stride V boxCut : ℤ),?_,?_,?_,?_⟩
    · simp [update_frame_setLocal]
    · intro i hi
      by_cases he : i = j
      · subst i; simp
      · rw [Function.update_of_ne (by omega),hkeepCall (ptrBase+i) ⟨by omega,Or.inl (by omega)⟩]
        exact hptrs i (by omega)
    · intro i hi
      by_cases he : i = j
      · subst i
        apply boxStored_of_on hnew
        intro x hx₀ hx₁
        exact Function.update_of_ne (Nat.ne_of_gt (hwriteBelow.trans_le hx₀)) _ _
      · have hij : i < j := by omega
        apply boxStored_of_on (hboxes i hij)
        intro x hx₀ hx₁
        rw [Function.update_of_ne (by omega)]
        apply hkeepCall x
        have hm := Nat.mul_le_mul_right (stride V boxCut) (show i+1 ≤ j by omega)
        change x < boxBase+i*stride V boxCut+stride V boxCut at hx₁
        constructor
        · nlinarith
        · exact Or.inl (by nlinarith)
    · intro i hi
      rw [Function.update_of_ne (by omega)]
      exact (hkeepCall i ⟨by omega,Or.inl (by omega)⟩).trans (hkeep i hi)
  case done =>
    rintro _ _ ⟨a,b,addr,r,μ',rfl,hptrs,hboxes,hkeep⟩
    refine ⟨?_,hboxes,?_,?_,hkeep⟩
    · intro i hi
      have hin : i < n := by simpa using hi
      simpa only [List.getElem_map,List.getElem_ofFn,Nat.cast_add,Nat.cast_mul] using hptrs i hin
    · exact LightSignedLeafBatch.storedThrough_of_on hstoredL (by intro i _ hi; exact hkeep i (by omega))
    · exact LightSignedLeafBatch.storedThrough_of_on hstoredR (by intro i _ hi; exact hkeep i (by omega))
  case bound =>
    rintro j _ hj _ ⟨a,b,addr,r,μ',rfl,_,_,_⟩
    ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul] <;> omega)

theorem time_bound {W V cut offset n : ℕ} (hfit : offset+V ≤ W) (hcut : cut ≤ V) :
    time W V cut offset n ≤ 21000*(W+1)^4*(downsetCap V cut+1)*(n+1) := by
  have hs := LightReportingSuffixSetup.time_bound hfit hcut
  have hp : 1 ≤ (W+1)^4*(downsetCap V cut+1) := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have hm := Nat.mul_le_mul_left n hs
  unfold time
  nlinarith

end ThreeSum.LightReportingSuffixCatalog
end

section
/-! unit: Submission.ThreeSum.LightReportingSuffixCatalogSetup (from Submission/Submission/ThreeSum/LightReportingSuffixCatalogSetup.lean) -/

/-! # Suffix catalog construction computes its own physical table stride -/

namespace ThreeSum.LightReportingSuffixCatalogSetup

open Light ThreeSum.SubsetAddress ThreeSum.LightPascal ThreeSum.LightSubsetAddress
open ReportingHostSuffix LightReportingSuffixCatalog

variable {lim : Limits}

def body (pSize pCatalog : ℕ) : Stmt :=
  (Stmt.seq (
  .call pSize [v 6,v 2,v 16] 17 ) (Stmt.seq (
  .set 18 ((Expr.op Op.mul (((Expr.op Op.add (v 6 ) ( k 1))) ) ( v 17))) ) (
  .call pCatalog [v 0,v 1,v 2,v 3,v 4,v 5,v 6,v 7,v 8,v 9,v 10,v 11,v 12,
    v 13,v 14,v 18,v 15,v 16] 0
)))

def program : Program := LightReportingSuffixCatalog.program ++ [body 9 30]

def time (W V cut offset n : ℕ) : ℕ :=
  LightDownsetSize.time V+LightReportingSuffixCatalog.time W V cut offset n+100

theorem program_meets
    {μ : ℕ → ℤ} {W V offset cut boxCut stage cL cR baseL baseR inL inR n ptrBase boxBase maskBase work B D d : ℕ}
    (hfit : offset+V ≤ W) (preL preR : ℕ → Finset (Fin W)) (f g : Finset (Fin W) → ℤ)
    (hw : (lim.space : ℤ) ≤ lim.word) (hcut : cut ≤ W) (hboxCut : boxCut ≤ V) (hstage : stage ≤ W)
    (hn : 0 < n)
    (hdataL : baseL+(W+1)*downsetCap W cut ≤ ptrBase)
    (hdataR : baseR+(W+1)*downsetCap W cut ≤ ptrBase)
    (hinL : inL+n ≤ ptrBase) (hinR : inR+n ≤ ptrBase)
    (hptr : ptrBase+n ≤ boxBase) (hbox : boxBase+n*stride V boxCut ≤ maskBase)
    (hmasks : maskBase+downsetCap V boxCut ≤ work)
    (hspace : work+1+tableSize W+(W+1) ≤ lim.space)
    (hword : (((W+1)*2^(W+1) : ℕ) : ℤ) ≤ lim.word)
    (hvalueWord : ((2^V*((2^stage*B)*(2^stage*D)) : ℕ) : ℤ) ≤ lim.word)
    (hcardL : ∀ i < n, (preL i).card = cL) (hcardR : ∀ i < n, (preR i).card = cR)
    (hpreL : cL+boxCut ≤ cut) (hpreR : cR+boxCut ≤ cut)
    (hf : ∀ S, S.card ≤ cut → |f S| ≤ B) (hg : ∀ S, S.card ≤ cut → |g S| ≤ D)
    (hstoredL : LightZetaStages.StoredThrough μ baseL cut f W)
    (hstoredR : LightZetaStages.StoredThrough μ baseR cut g W)
    (hreadL : ∀ i < n, μ (inL+i) = (subsetMask (preL i) : ℤ))
    (hreadR : ∀ i < n, μ (inR+i) = (subsetMask (preR i) : ℤ))
    (hd : d+W+13 ≤ lim.depth) :
    Meets lim program 31 d
      [W,cut,boxCut,stage,cL,cR,V,offset,baseL,baseR,inL,inR,n,ptrBase,boxBase,maskBase,work]
      μ (time W V boxCut offset n)
      (fun _ μ' =>
        SegN μ' ptrBase (List.ofFn fun i : Fin n => boxBase+i.val*stride V boxCut) ∧
        (∀ i < n, LightBoxStages.StoredThrough μ' (boxBase+i*stride V boxCut) boxCut
          (leafWeight hfit f g stage (preL i) (preR i)) V) ∧
        LightZetaStages.StoredThrough μ' baseL cut f W ∧
        LightZetaStages.StoredThrough μ' baseR cut g W ∧
        Kept μ μ' ptrBase) := by
  have hV : V ≤ W := by omega
  have hstride : stride V boxCut ≤ lim.space :=
    (Nat.le_mul_of_pos_left _ hn).trans (by omega)
  have hstrideWord : (((V+1)*downsetCap V boxCut : ℕ) : ℤ) ≤ lim.word :=
    (Int.ofNat_le.mpr hstride).trans hw
  have hstrideWordZ : ((V : ℤ)+1)*(downsetCap V boxCut : ℤ) ≤ lim.word := by
    simpa only [Nat.cast_add,Nat.cast_mul,Nat.cast_one] using hstrideWord
  have hstrideNonneg : 0 ≤ ((V : ℤ)+1)*(downsetCap V boxCut : ℤ) := by positivity
  apply Meets.of_body (p := 31) (by rfl : program[31]? = some (body 9 30))
  unfold body time
  have hc := (LightDownsetSize.meets (P := LightReportingSuffixSetup.program) (pMain := 9)
    (d := d+1) (μ := μ) (L := V) (cut := boxCut) (work := work)
    LightReportingSuffixSetup.procs.size LightReportingSuffixSetup.procs.setup
    LightReportingSuffixSetup.procs.offset hw
    (LightReportingSuffixCell.small_space hV hspace)
    (LightReportingSuffixCell.small_word hV hword) hboxCut (by omega)).append
      [LightReportingSuffixCatalog.body 29,body 9 30]
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      first
        | refine Ends.callToThen (hc _ (by omega)) ?_ ?_ ?_ ?_
        | refine Ends.callToThen hc ?_ ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, LightDownsetSize.time, LightReportingSuffixCatalog.time, ]; first | omega | (ring_nf; omega)) | omega | (simp [LightDownsetSize.time, LightReportingSuffixCatalog.time] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => omega
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, LightDownsetSize.time, LightReportingSuffixCatalog.time] <;> omega)
      on_goal -1 => (rintro sizeRet μ₁ ⟨hsize,hkeepSize⟩; try with_unfolding_none refine Ends.skip ?_))
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.setToThen (stride V boxCut : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hsize, stride, hstrideWord, hstrideWordZ, hstrideNonneg, LightDownsetSize.time, LightReportingSuffixCatalog.time, ]; first | omega | (ring_nf; omega)) | omega | (simp [hsize, stride, hstrideWord, hstrideWordZ, hstrideNonneg, LightDownsetSize.time, LightReportingSuffixCatalog.time] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, hsize, stride, hstrideWord, hstrideWordZ, hstrideNonneg, LightDownsetSize.time, LightReportingSuffixCatalog.time] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
  have hstoredL₁ := LightSignedLeafBatch.storedThrough_of_on hstoredL
    (by intro i _ hi; exact hkeepSize i (by omega))
  have hstoredR₁ := LightSignedLeafBatch.storedThrough_of_on hstoredR
    (by intro i _ hi; exact hkeepSize i (by omega))
  have hreadL₁ : ∀ i < n, μ₁ (inL+i) = (subsetMask (preL i) : ℤ) := by
    intro i hi
    exact (hkeepSize _ (by omega)).trans (hreadL i hi)
  have hreadR₁ : ∀ i < n, μ₁ (inR+i) = (subsetMask (preR i) : ℤ) := by
    intro i hi
    exact (hkeepSize _ (by omega)).trans (hreadR i hi)
  have hcat := (LightReportingSuffixCatalog.program_meets (d := d+1) (μ := μ₁)
    hfit preL preR f g hw hcut hboxCut hstage hdataL hdataR hinL hinR hptr hbox hmasks
    hspace hword hvalueWord hcardL hcardR hpreL hpreR hf hg hstoredL₁ hstoredR₁ hreadL₁ hreadR₁
    (by omega)).append [body 9 30]
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      first
        | refine Ends.callToThen (hcat _ (by omega)) ?_ ?_ ?_ ?_
        | refine Ends.callToThen hcat ?_ ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, LightDownsetSize.time, LightReportingSuffixCatalog.time, ]; first | omega | (ring_nf; omega)) | omega | (simp [LightDownsetSize.time, LightReportingSuffixCatalog.time] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => omega
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, LightDownsetSize.time, LightReportingSuffixCatalog.time] <;> omega)
      on_goal -1 => (rintro result μ₂ ⟨hptrs,hboxes,hL,hR,hkeepCat⟩; try with_unfolding_none refine Ends.skip ?_))
  refine ⟨hptrs,hboxes,hL,hR,?_⟩
  intro i hi
  exact (hkeepCat i hi).trans (hkeepSize i (by omega))

theorem time_bound {W V cut offset n : ℕ} (hfit : offset+V ≤ W) (hcut : cut ≤ V) :
    time W V cut offset n ≤ 23000*(W+1)^4*(downsetCap V cut+1)*(n+1) := by
  have hc := LightReportingSuffixCatalog.time_bound (n := n) hfit hcut
  have hs := LightDownsetSize.time_bound V
  have hV : V ≤ W := by omega
  have hp : (V+1)^2 ≤ (W+1)^4 :=
    (Nat.pow_le_pow_left (Nat.succ_le_succ hV) 2).trans
      (Nat.pow_le_pow_right (by omega) (by decide))
  have hpos : 1 ≤ (W+1)^4*(downsetCap V cut+1)*(n+1) := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have hm : (W+1)^4 ≤ (W+1)^4*(downsetCap V cut+1)*(n+1) :=
    (Nat.le_mul_of_pos_right _ (by omega)).trans (Nat.le_mul_of_pos_right _ (by omega))
  unfold time
  nlinarith

end ThreeSum.LightReportingSuffixCatalogSetup
end

section
/-! unit: Submission.ThreeSum.LightReportingPrefixCatalog (from Submission/Submission/ThreeSum/LightReportingPrefixCatalog.lean) -/

/-!
# Actual complete shared prefix catalog from the original source tables

A single closed program constructs every aligned prefix-mask pair, reads its
computed count header, and builds all local suffix box tables. The original
record order is exact; no supplied enumeration, count, or table pointer is
used as an algorithmic oracle.
-/

namespace ThreeSum.LightReportingPrefixCatalog

open Light ThreeSum.SubsetAddress ThreeSum.LightPascal ThreeSum.LightSubsetAddress
open ReportingHostPrefixCatalog ReportingHostPrefixOrder ReportingHostSuffix
open LightReportingSuffixCatalog

set_option maxHeartbeats 1800000
set_option maxRecDepth 8000

variable {lim : Limits}

def count (h k : ℕ) : ℕ := (LightReportingPrefixArrays.localCount (512*h) h)^k

def body (pPrefixes pCatalog : ℕ) : Stmt :=
  (Stmt.seq (
  .call pPrefixes [v 8,v 9,v 10,v 11,v 12,v 13,v 14,v 15,v 19] 20 ) (Stmt.seq (
  .set 21 (M (v 20)) ) (Stmt.seq (
  .set 22 ((Expr.op Op.sub (v 20 ) ( v 14))) ) (Stmt.seq (
  .set 23 ((Expr.op Op.add (v 15 ) ( v 22))) ) (Stmt.seq (
  .set 24 ((Expr.op Op.add (v 20 ) ( k 1))) ) (Stmt.seq (
  .set 25 ((Expr.op Op.add (v 23 ) ( k 1))) ) (Stmt.seq (
  .set 26 ((Expr.op Op.mul (v 10 ) ( v 9))) ) (Stmt.seq (
  .call pCatalog [v 0,v 1,v 2,v 3,v 26,v 26,v 4,v 5,v 6,v 7,v 24,v 25,v 21,
    v 16,v 17,v 18,v 19] 27 ) (
  .set 0 (v 20)
)))))))))

def program : Program :=
  ReportingHostRelocation.program LightReportingPrefixArrays.program LightReportingSuffixCatalogSetup.program ++
    [body 10 42]

def time (h J k boxCut : ℕ) : ℕ :=
  LightReportingPrefixArrays.time (512*h) h k+
    LightReportingSuffixCatalogSetup.time (J*(512*h)) ((J-k)*(512*h)) boxCut (k*(512*h)) (count h k)+500

theorem count_eq_length (h k : ℕ) : count h k = (prefixes h k).length :=
  (prefixes_length h k).symm

theorem count_pos (h k : ℕ) : 0 < count h k := by
  exact Nat.pow_pos (Nat.mul_pos (Nat.choose_pos (by omega)) (Nat.choose_pos (by omega)))

theorem readL {h J k a : ℕ} {μ : ℕ → ℤ} (hk : k ≤ J)
    (hs : Seg μ a (RadixKeyLists.values ((2^(512*h) : ℕ) : ℤ)
      (ReportingHostPairSegments.leftMasks (512*h) h) k)) :
    ∀ i < count h k, μ (a+i) = (subsetMask (preL h J k i) : ℤ) := by
  rw [ReportingHostPrefixOrder.left_values hk] at hs
  intro i hi
  have hi' : i < (prefixes h k).length := by rwa [← count_eq_length]
  have hh := hs i (by simpa only [leftSets,List.length_map] using hi')
  simpa only [leftSets,List.getElem_map,preL_get hi'] using hh

theorem readR {h J k a : ℕ} {μ : ℕ → ℤ} (hk : k ≤ J)
    (hs : Seg μ a (RadixKeyLists.values ((2^(512*h) : ℕ) : ℤ)
      (ReportingHostPairSegments.rightMasks (512*h) h) k)) :
    ∀ i < count h k, μ (a+i) = (subsetMask (preR h J k i) : ℤ) := by
  rw [ReportingHostPrefixOrder.right_values hk] at hs
  intro i hi
  have hi' : i < (prefixes h k).length := by rwa [← count_eq_length]
  have hh := hs i (by simpa only [rightSets,List.length_map] using hi')
  simpa only [rightSets,List.getElem_map,preR_get hi'] using hh

theorem program_meets {μ : ℕ → ℤ}
    {h J k cut boxCut baseL baseR srcS pairL pairR stageL stageR ptrBase boxBase maskBase work B D d : ℕ}
    (hk : k ≤ J) (f g : Finset (Fin (J*(512*h))) → ℤ)
    (hw : (lim.space : ℤ) ≤ lim.word)
    (hcut : cut ≤ J*(512*h)) (hboxCut : boxCut ≤ (J-k)*(512*h))
    (hdataL : baseL+(J*(512*h)+1)*downsetCap (J*(512*h)) cut ≤ srcS)
    (hdataR : baseR+(J*(512*h)+1)*downsetCap (J*(512*h)) cut ≤ srcS)
    (hS : srcS+(512*h).choose h ≤ pairL)
    (hL : pairL+LightReportingPrefixArrays.localCount (512*h) h ≤ pairR)
    (hR : pairR+LightReportingPrefixArrays.localCount (512*h) h ≤ stageL)
    (hstageL : LightRadixKeys.space stageL (LightReportingPrefixArrays.localCount (512*h) h) k ≤ stageR)
    (hstageR : LightRadixKeys.space stageR (LightReportingPrefixArrays.localCount (512*h) h) k ≤ ptrBase)
    (hptr : ptrBase+count h k ≤ boxBase)
    (hbox : boxBase+count h k*stride ((J-k)*(512*h)) boxCut ≤ maskBase)
    (hmasks : maskBase+downsetCap ((J-k)*(512*h)) boxCut ≤ work)
    (hpairSpace : work+2*(512*h)+2 ≤ lim.space)
    (hspace : work+1+tableSize (J*(512*h))+(J*(512*h)+1) ≤ lim.space)
    (hpowWord : ((2^(512*h+1) : ℕ) : ℤ) ≤ lim.word)
    (hkeysWord : (LightRadixKeys.word (2^(512*h)) (2^(512*h)) k : ℤ) ≤ lim.word)
    (hword : (((J*(512*h)+1)*2^(J*(512*h)+1) : ℕ) : ℤ) ≤ lim.word)
    (hvalueWord : ((2^((J-k)*(512*h))*
      ((2^((J-k)*(512*h))*B)*(2^((J-k)*(512*h))*D)) : ℕ) : ℤ) ≤ lim.word)
    (hpre : k*h+boxCut ≤ cut)
    (hf : ∀ S, S.card ≤ cut → |f S| ≤ B) (hg : ∀ S, S.card ≤ cut → |g S| ≤ D)
    (hstoredL : LightZetaStages.StoredThrough μ baseL cut f (J*(512*h)))
    (hstoredR : LightZetaStages.StoredThrough μ baseR cut g (J*(512*h)))
    (hdPair : d+512*h+k+5 ≤ lim.depth) (hd : d+J*(512*h)+14 ≤ lim.depth) :
    Meets lim program 43 d
      [J*(512*h),cut,boxCut,(J-k)*(512*h),(J-k)*(512*h),k*(512*h),baseL,baseR,
        512*h,h,k,srcS,pairL,pairR,stageL,stageR,ptrBase,boxBase,maskBase,work]
      μ (time h J k boxCut)
      (fun r μ' =>
        r = (stageL+LightRadixKeys.offset (LightReportingPrefixArrays.localCount (512*h) h) k : ℕ) ∧
        SegN μ' ptrBase (List.ofFn fun i : Fin (count h k) =>
          boxBase+i.val*stride ((J-k)*(512*h)) boxCut) ∧
        (∀ i < count h k, LightBoxStages.StoredThrough μ'
          (boxBase+i*stride ((J-k)*(512*h)) boxCut) boxCut
          (leafWeight (block_fit hk) f g ((J-k)*(512*h)) (preL h J k i) (preR h J k i))
          ((J-k)*(512*h))) ∧
        LightZetaStages.StoredThrough μ' baseL cut f (J*(512*h)) ∧
        LightZetaStages.StoredThrough μ' baseR cut g (J*(512*h)) ∧
        μ' (stageL+LightRadixKeys.offset (LightReportingPrefixArrays.localCount (512*h) h) k) =
          (count h k : ℤ) ∧
        (∀ i < count h k,
          μ' (stageL+LightRadixKeys.offset (LightReportingPrefixArrays.localCount (512*h) h) k+1+i) =
            (subsetMask (preL h J k i) : ℤ)) ∧
        (∀ i < count h k,
          μ' (stageR+LightRadixKeys.offset (LightReportingPrefixArrays.localCount (512*h) h) k+1+i) =
            (subsetMask (preR h J k i) : ℤ)) ∧
        Kept μ μ' srcS) := by
  have hn := count_pos h k
  have hstageOrder : stageL ≤ stageR := by unfold LightRadixKeys.space at hstageL; omega
  have hptrOrder : stageR ≤ ptrBase := by unfold LightRadixKeys.space at hstageR; omega
  have hprefixEndL : stageL+LightRadixKeys.offset (LightReportingPrefixArrays.localCount (512*h) h) k+1+
      count h k ≤ ptrBase := hstageL.trans hptrOrder
  have hprefixEndR : stageR+LightRadixKeys.offset (LightReportingPrefixArrays.localCount (512*h) h) k+1+
      count h k ≤ ptrBase := hstageR
  have hkhWord : ((k*h : ℕ) : ℤ) ≤ lim.word :=
    (Int.ofNat_le.mpr (by omega : k*h ≤ lim.space)).trans hw
  have hkhWordZ : (k : ℤ)*(h : ℤ) ≤ lim.word := by simpa only [Nat.cast_mul] using hkhWord
  have hwidth : (J-k)*(512*h) ≤ J*(512*h) := Nat.mul_le_mul_right _ (Nat.sub_le _ _)
  apply Meets.of_body (p := 43) (by rfl : program[43]? = some (body 10 42))
  unfold body time
  have hp := ((LightReportingPrefixArrays.program_meets (d := d+1) (μ := μ)
    hw (by omega) hS hL hR hstageL (hstageR.trans (by omega)) hpairSpace hpowWord hkeysWord (by omega)).append
      (LightReportingSuffixCatalogSetup.program.map
        (ReportingHostRelocation.relocate LightReportingPrefixArrays.program.length))).append [body 10 42]
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      first
        | refine Ends.callToThen (hp _ (by omega)) ?_ ?_ ?_ ?_
        | refine Ends.callToThen hp ?_ ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, LightReportingPrefixArrays.time, LightReportingSuffixCatalogSetup.time, ]; first | omega | (ring_nf; omega)) | omega | (simp [LightReportingPrefixArrays.time, LightReportingSuffixCatalogSetup.time] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => omega
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, LightReportingPrefixArrays.time, LightReportingSuffixCatalogSetup.time] <;> omega)
      on_goal -1 => (rintro leftHead μ₁ ⟨hhead,hcountL,hcountR,hleftArray,hrightArray,hkeepArrays⟩; try with_unfolding_none refine Ends.skip ?_))
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.setToThen (count h k : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hhead, hcountL, count, LightReportingPrefixArrays.time, LightReportingSuffixCatalogSetup.time, ]; first | omega | (ring_nf; omega)) | omega | (simp [hhead, hcountL, count, LightReportingPrefixArrays.time, LightReportingSuffixCatalogSetup.time] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, hhead, hcountL, count, LightReportingPrefixArrays.time, LightReportingSuffixCatalogSetup.time] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.setToThen (LightRadixKeys.offset (LightReportingPrefixArrays.localCount (512*h) h) k : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hhead, LightReportingPrefixArrays.time, LightReportingSuffixCatalogSetup.time, ]; first | omega | (ring_nf; omega)) | omega | (simp [hhead, LightReportingPrefixArrays.time, LightReportingSuffixCatalogSetup.time] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, hhead, LightReportingPrefixArrays.time, LightReportingSuffixCatalogSetup.time] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.setToThen (stageR+LightRadixKeys.offset (LightReportingPrefixArrays.localCount (512*h) h) k : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, LightReportingPrefixArrays.time, LightReportingSuffixCatalogSetup.time, ]; first | omega | (ring_nf; omega)) | omega | (simp [LightReportingPrefixArrays.time, LightReportingSuffixCatalogSetup.time] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, LightReportingPrefixArrays.time, LightReportingSuffixCatalogSetup.time] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.setToThen (stageL+LightRadixKeys.offset (LightReportingPrefixArrays.localCount (512*h) h) k+1 : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hhead, LightReportingPrefixArrays.time, LightReportingSuffixCatalogSetup.time, ]; first | omega | (ring_nf; omega)) | omega | (simp [hhead, LightReportingPrefixArrays.time, LightReportingSuffixCatalogSetup.time] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, hhead, LightReportingPrefixArrays.time, LightReportingSuffixCatalogSetup.time] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.setToThen (stageR+LightRadixKeys.offset (LightReportingPrefixArrays.localCount (512*h) h) k+1 : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, LightReportingPrefixArrays.time, LightReportingSuffixCatalogSetup.time, ]; first | omega | (ring_nf; omega)) | omega | (simp [LightReportingPrefixArrays.time, LightReportingSuffixCatalogSetup.time] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, LightReportingPrefixArrays.time, LightReportingSuffixCatalogSetup.time] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.setToThen (k*h : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hkhWord, hkhWordZ, LightReportingPrefixArrays.time, LightReportingSuffixCatalogSetup.time, ]; first | omega | (ring_nf; omega)) | omega | (simp [hkhWord, hkhWordZ, LightReportingPrefixArrays.time, LightReportingSuffixCatalogSetup.time] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, hkhWord, hkhWordZ, LightReportingPrefixArrays.time, LightReportingSuffixCatalogSetup.time] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
  have hstoredL₁ := LightSignedLeafBatch.storedThrough_of_on hstoredL
    (by intro i _ hi; exact hkeepArrays i (by omega))
  have hstoredR₁ := LightSignedLeafBatch.storedThrough_of_on hstoredR
    (by intro i _ hi; exact hkeepArrays i (by omega))
  have hc := (ReportingHostRelocation.meets
    (LightReportingSuffixCatalogSetup.program_meets (d := d+1) (μ := μ₁)
      (block_fit hk) (preL h J k) (preR h J k) f g hw hcut hboxCut hwidth hn
      (hdataL.trans (by omega)) (hdataR.trans (by omega)) hprefixEndL hprefixEndR hptr hbox hmasks
      hspace hword hvalueWord
      (by intro i hi; exact preL_card hk (by rwa [← count_eq_length]))
      (by intro i hi; exact preR_card hk (by rwa [← count_eq_length]))
      hpre hpre hf hg hstoredL₁ hstoredR₁ (readL hk hleftArray) (readR hk hrightArray) (by omega))
    LightReportingPrefixArrays.program).append [body 10 42]
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      first
        | refine Ends.callToThen (hc _ (by omega)) ?_ ?_ ?_ ?_
        | refine Ends.callToThen hc ?_ ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, count, LightReportingPrefixArrays.time, LightReportingSuffixCatalogSetup.time, ]; first | omega | (ring_nf; omega)) | omega | (simp [count, LightReportingPrefixArrays.time, LightReportingSuffixCatalogSetup.time] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => omega
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, count, LightReportingPrefixArrays.time, LightReportingSuffixCatalogSetup.time] <;> omega)
      on_goal -1 => (rintro result μ₂ ⟨hptrs,hboxes,hsourceL,hsourceR,hkeepCatalog⟩; try with_unfolding_none refine Ends.skip ?_))
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.setToThen (stageL+LightRadixKeys.offset (LightReportingPrefixArrays.localCount (512*h) h) k : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hhead, LightReportingPrefixArrays.time, LightReportingSuffixCatalogSetup.time, ]; first | omega | (ring_nf; omega)) | omega | (simp [hhead, LightReportingPrefixArrays.time, LightReportingSuffixCatalogSetup.time] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, hhead, LightReportingPrefixArrays.time, LightReportingSuffixCatalogSetup.time] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
  refine ⟨by simp,hptrs,hboxes,hsourceL,hsourceR,?_,?_,?_,?_⟩
  · exact (hkeepCatalog _ (by omega)).trans hcountL
  · intro i hi
    exact (hkeepCatalog _ (by omega)).trans (readL hk hleftArray i hi)
  · intro i hi
    exact (hkeepCatalog _ (by omega)).trans (readR hk hrightArray i hi)
  · intro i hi
    exact (hkeepCatalog i (by omega)).trans (hkeepArrays i hi)

end ThreeSum.LightReportingPrefixCatalog
end

section
/-! unit: Submission.ThreeSum.ReportingHostPackedCatalog (from Submission/Submission/ThreeSum/ReportingHostPackedCatalog.lean) -/

/-!
# Exact sorted lookup of a prefix catalog record

Each original catalog position is retained as the low digit of a packed
integer. A sorted search uses the upper end of the requested key's interval;
the unique prefix-key proof forces that hit to be the original record, and
remainder recovers its unchanged catalog index.
-/

namespace ThreeSum.ReportingHostPackedCatalog

open ThreeSum.SubsetAddress ReportingHostPrefixCatalog ReportingHostPrefixOrder

set_option maxHeartbeats 600000

def pairKey (radix left right : ℕ) : ℕ := left+radix*right

def packed (key : ℕ → ℕ) (n i : ℕ) : ℕ := key i*(n+1)+i

def codes (key : ℕ → ℕ) (n : ℕ) : List ℤ := List.ofFn fun i : Fin n => (packed key n i.val : ℤ)

theorem codes_length (key : ℕ → ℕ) (n : ℕ) : (codes key n).length=n := by simp [codes]

theorem pairKey_lt {radix left right : ℕ} (hl : left < radix) (hr : right < radix) :
    pairKey radix left right < radix^2 := by unfold pairKey; nlinarith

theorem pairKey_injective {radix l r l' r' : ℕ} (hl : l < radix) (hl' : l' < radix)
    (he : pairKey radix l r = pairKey radix l' r') : l=l' ∧ r=r' := by
  have hm := congrArg (fun x => x%radix) he
  have hlr : l=l' := by simpa [pairKey,Nat.add_mod,Nat.mod_eq_of_lt hl,Nat.mod_eq_of_lt hl'] using hm
  refine ⟨hlr,?_⟩
  unfold pairKey at he
  rw [hlr] at he
  nlinarith

theorem packed_lt {key : ℕ → ℕ} {n i U : ℕ} (hi : i < n) (hk : key i < U) :
    packed key n i < U*(n+1) := by unfold packed; nlinarith

theorem packed_mod {key : ℕ → ℕ} {n i : ℕ} (hi : i < n) : packed key n i%(n+1)=i := by
  simp [packed,Nat.add_mod,Nat.mod_eq_of_lt (show i < n+1 by omega)]

theorem packed_emod {key : ℕ → ℕ} {n i : ℕ} (hi : i < n) :
    ((packed key n i : ℕ) : ℤ)%((n+1 : ℕ) : ℤ) = (i : ℤ) := by
  exact_mod_cast packed_mod (key := key) hi

theorem packed_interval_unique {key : ℕ → ℕ} {n i j : ℕ}
    (hi : i < n) (hj : j < n)
    (hunique : ∀ a < n, ∀ b < n, key a=key b → a=b)
    (hlo : packed key n i ≤ packed key n j)
    (hhi : packed key n j ≤ key i*(n+1)+n) : i=j := by
  have hle : key i ≤ key j := by
    by_contra hh
    have hh' : key j+1 ≤ key i := by omega
    unfold packed at hlo
    nlinarith
  have hge : key j ≤ key i := by
    by_contra hh
    have hh' : key i+1 ≤ key j := by omega
    unfold packed at hhi
    nlinarith
  exact hunique i hi j hj (Nat.le_antisymm hle hge)

theorem sorted_getD_le {S : List ℤ} (hs : S.Pairwise (· ≤ ·)) :
    ∀ i j, i ≤ j → j < S.length → S.getD i 0 ≤ S.getD j 0 := by
  intro i j hij hj
  by_cases he : i=j
  · subst j; exact le_rfl
  · rw [List.getD_eq_getElem _ _ (by omega),List.getD_eq_getElem _ _ hj]
    exact List.pairwise_iff_getElem.mp hs i j (by omega) hj (by omega)

theorem upperBound_hit {key : ℕ → ℕ} {n i : ℕ} {S : List ℤ}
    (hi : i < n) (hunique : ∀ a < n, ∀ b < n, key a=key b → a=b)
    (hperm : S.Perm (codes key n)) (hs : S.Pairwise (· ≤ ·)) :
    let K := BinarySearch.upperBound (fun j => S.getD j 0) n ((key i*(n+1)+n : ℕ) : ℤ)
    0 < K ∧ K ≤ n ∧ S.getD (K-1) 0 = (packed key n i : ℤ) := by
  dsimp only
  have hlen : S.length=n := hperm.length_eq.trans (codes_length key n)
  have hsorted : ∀ a b, a ≤ b → b < n → S.getD a 0 ≤ S.getD b 0 := by
    simpa only [hlen] using sorted_getD_le hs
  have hpart := BinarySearch.upperBound_correct (fun j => S.getD j 0) n
    ((key i*(n+1)+n : ℕ) : ℤ) hsorted
  rcases hpart with ⟨hKn,hbelow,habove⟩
  have htarget : (packed key n i : ℤ) ∈ S := by
    apply hperm.mem_iff.mpr
    exact List.mem_ofFn.mpr ⟨⟨i,hi⟩,rfl⟩
  obtain ⟨j,hj,hjRead⟩ := List.mem_iff_getElem.mp htarget
  have hjn : j < n := by omega
  have hjRead' : S.getD j 0 = (packed key n i : ℤ) := by
    simpa only [List.getD_eq_getElem _ _ hj] using hjRead
  have htargetUpper : (packed key n i : ℤ) ≤ ((key i*(n+1)+n : ℕ) : ℤ) := by
    exact_mod_cast (show packed key n i ≤ key i*(n+1)+n by unfold packed; omega)
  have hjK : j < BinarySearch.upperBound (fun j => S.getD j 0) n ((key i*(n+1)+n : ℕ) : ℤ) := by
    by_contra hh
    have hx := habove j (by omega) hjn
    dsimp only at hx
    rw [hjRead'] at hx
    omega
  refine ⟨by omega,hKn,?_⟩
  have hlast : BinarySearch.upperBound (fun j => S.getD j 0) n ((key i*(n+1)+n : ℕ) : ℤ)-1 < n := by omega
  have hlast' : BinarySearch.upperBound (fun j => S.getD j 0) n ((key i*(n+1)+n : ℕ) : ℤ)-1 < S.length := by omega
  have hmem : S.getD (BinarySearch.upperBound (fun j => S.getD j 0) n
      ((key i*(n+1)+n : ℕ) : ℤ)-1) 0 ∈ S := by
    rw [List.getD_eq_getElem _ _ hlast']
    exact List.getElem_mem _
  obtain ⟨b,hb⟩ := List.mem_ofFn.mp (hperm.mem_iff.mp hmem)
  have hlo := hsorted j _ (by omega) hlast
  rw [hjRead',← hb] at hlo
  have hhi := hbelow _ (by omega : BinarySearch.upperBound (fun j => S.getD j 0) n
    ((key i*(n+1)+n : ℕ) : ℤ)-1 <
      BinarySearch.upperBound (fun j => S.getD j 0) n ((key i*(n+1)+n : ℕ) : ℤ))
  dsimp only at hhi
  rw [← hb] at hhi
  have he : i=b.val := packed_interval_unique hi b.isLt hunique (by exact_mod_cast hlo) (by exact_mod_cast hhi)
  exact hb.symm.trans (by rw [he])

def prefixKey (h J k i : ℕ) : ℕ :=
  pairKey (2^(J*(512*h))) (subsetMask (preL h J k i)) (subsetMask (preR h J k i))

theorem prefixKey_lt (h J k i : ℕ) : prefixKey h J k i < 2^(2*(J*(512*h))) := by
  have hh := pairKey_lt (subsetMask_isMask (preL h J k i)).1 (subsetMask_isMask (preR h J k i)).1
  simpa only [prefixKey,← pow_mul,Nat.mul_comm] using hh

theorem prefixKey_unique {h J k : ℕ} (hk : k ≤ J) :
    ∀ i < LightReportingPrefixCatalog.count h k,
    ∀ j < LightReportingPrefixCatalog.count h k,
      prefixKey h J k i=prefixKey h J k j → i=j := by
  intro i hi j hj he
  have hp := pairKey_injective (subsetMask_isMask (preL h J k i)).1
    (subsetMask_isMask (preL h J k j)).1 he
  exact maskPair_unique hk (by rwa [← LightReportingPrefixCatalog.count_eq_length])
    (by rwa [← LightReportingPrefixCatalog.count_eq_length]) hp.1 hp.2

theorem prefix_count_le_pow {h J k : ℕ} (hk : k ≤ J) :
    LightReportingPrefixCatalog.count h k ≤ 2^(2*(J*(512*h))) := by
  have hhalf : 2*h ≤ 512*h := by omega
  have he : LightReportingPrefixArrays.localCount (512*h) h ≤ 2^(2*(512*h)) := by
    calc
      _ ≤ 2^(512*h)*2^(2*h) := Nat.mul_le_mul (Nat.choose_le_two_pow _ _) (Nat.choose_le_two_pow _ _)
      _ ≤ 2^(512*h)*2^(512*h) := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hhalf)
      _ = 2^(2*(512*h)) := by rw [← pow_add]; congr 1; omega
  calc
    _ ≤ (2^(2*(512*h)))^k := Nat.pow_le_pow_left he k
    _ = 2^(2*(k*(512*h))) := by rw [← pow_mul]; congr 1; ring
    _ ≤ 2^(2*(J*(512*h))) := Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hk))

end ThreeSum.ReportingHostPackedCatalog
end

section
/-! unit: Submission.ThreeSum.LightReportingPackKeys (from Submission/Submission/ThreeSum/LightReportingPackKeys.lean) -/

/-! # The actual linear pass that packs prefix keys and original catalog indices -/

namespace ThreeSum.LightReportingPackKeys

open Light LightArray ReportingHostPackedCatalog

variable {lim : Limits} {P : Program} {d : ℕ}

def body : Stmt :=
  pass 5 (v 2) (v 4)
    ((Expr.op Op.add (((Expr.op Op.mul (((Expr.op Op.add (M ((Expr.op Op.add (v 0 ) ( v 5))) ) ( (Expr.op Op.mul (v 3 ) ( M ((Expr.op Op.add (v 1 ) ( v 5)))))))) ) ( ((Expr.op Op.add (v 2 ) ( k 1)))))) ) ( v 5)))

def time (n : ℕ) : ℕ := 50*n+10

def word (radix n : ℕ) : ℕ := radix^2*(n+1)+n+radix+2

theorem meets {p inL inR n radix dst : ℕ} {μ : ℕ → ℤ}
    (hp : P[p]? = some body) (left right : ℕ → ℕ)
    (hw : (lim.space : ℤ) ≤ lim.word)
    (hleft : inL+n ≤ dst) (hright : inR+n ≤ dst) (hdst : dst+n ≤ lim.space)
    (hword : (word radix n : ℤ) ≤ lim.word)
    (hreadL : ∀ i < n, μ (inL+i) = (left i : ℤ))
    (hreadR : ∀ i < n, μ (inR+i) = (right i : ℤ))
    (hboundL : ∀ i < n, left i < radix) (hboundR : ∀ i < n, right i < radix) :
    Meets lim P p d [inL,inR,n,radix,dst] μ (time n)
      (fun _ μ' => Seg μ' dst (codes (fun i => pairKey radix (left i) (right i)) n) ∧
        SameOutside μ μ' dst n) := by
  have hnWord : ((n+1 : ℕ) : ℤ) ≤ lim.word :=
    (Int.ofNat_le.mpr (by unfold word; omega : n+1 ≤ word radix n)).trans hword
  have hsepL : SourceSafe inL dst n := Or.inr (Or.inl hleft)
  have hsepR : SourceSafe inR dst n := Or.inr (Or.inl hright)
  refine .of_body hp (Ends.pass
    (fun i => (packed (fun j => pairKey radix (left j) (right j)) n i : ℤ))
    (fun i hi => ?_) ⟨?_,by ((try refine SameOn.cell ?_) <;> intro x hx <;> (first | ((repeat ((with_reducible rename SameOn _ _ _ => h); (try have := h x (by omega)); revert h)) <;> intros <;> simp only [Function.update_apply, wrote] at *; omega) | (simp [] at hx; (repeat ((with_reducible rename SameOn _ _ _ => h); (try have := h x (by omega)); revert h)) <;> intros <;> simp only [Function.update_apply, wrote] at *; omega) | ((repeat ((with_reducible rename SameOn _ _ _ => h); (try have := h x (by omega)); revert h)) <;> intros <;> simp only [Function.update_apply, wrote] at *; fail "The cell x may have changed.")))⟩ hw hdst rfl rfl (hT := by (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, time, ]; first | omega | (ring_nf; omega)) | omega | (simp [time] <;> first | omega | (ring_nf; omega)))))
  · have hrL := source_read (μ := μ)
      (f := fun i => (packed (fun j => pairKey radix (left j) (right j)) n i : ℤ)) hsepL hi
    have hrR := source_read (μ := μ)
      (f := fun i => (packed (fun j => pairKey radix (left j) (right j)) n i : ℤ)) hsepR hi
    have hb := pairKey_lt (hboundL i hi) (hboundR i hi)
    have hf := packed_lt (key := fun j => pairKey radix (left j) (right j)) hi hb
    simp only [packed,pairKey,Nat.cast_add,Nat.cast_mul,Nat.cast_one] at hrL hrR
    have hmN : radix*right i ≤ word radix n := by unfold pairKey at hb; unfold word; nlinarith
    have hkN : pairKey radix (left i) (right i) ≤ word radix n := by unfold word; nlinarith
    have hpN : pairKey radix (left i) (right i)*(n+1) ≤ word radix n := by
      simp only [packed] at hf
      unfold word
      omega
    have hfN : packed (fun j => pairKey radix (left j) (right j)) n i ≤ word radix n := by
      unfold word
      omega
    have hmZ : (radix : ℤ)*(right i : ℤ) ≤ lim.word := (by exact_mod_cast hmN :
      (radix : ℤ)*(right i : ℤ) ≤ (word radix n : ℤ)).trans hword
    have hkZ : (left i : ℤ)+(radix : ℤ)*(right i : ℤ) ≤ lim.word := (by exact_mod_cast hkN :
      (left i : ℤ)+(radix : ℤ)*(right i : ℤ) ≤ (word radix n : ℤ)).trans hword
    have hpZ : ((left i : ℤ)+(radix : ℤ)*(right i : ℤ))*((n : ℤ)+1) ≤ lim.word :=
      (by exact_mod_cast hpN :
        ((left i : ℤ)+(radix : ℤ)*(right i : ℤ))*((n : ℤ)+1) ≤ (word radix n : ℤ)).trans hword
    have hfZ : ((left i : ℤ)+(radix : ℤ)*(right i : ℤ))*((n : ℤ)+1)+(i : ℤ) ≤ lim.word :=
      (by exact_mod_cast hfN :
        ((left i : ℤ)+(radix : ℤ)*(right i : ℤ))*((n : ℤ)+1)+(i : ℤ) ≤ (word radix n : ℤ)).trans hword
    have hm0 : 0 ≤ (radix : ℤ)*(right i : ℤ) := by positivity
    have hp0 : 0 ≤ ((left i : ℤ)+(radix : ℤ)*(right i : ℤ))*((n : ℤ)+1) := by positivity
    ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, hrL, hrR, hreadL i hi, hreadR i hi, packed, pairKey] <;> omega)
  · intro i hi
    have hi' : i < n := by simpa only [codes,List.length_ofFn] using hi
    simpa only [codes,List.getElem_ofFn] using
      (wrote_done (μ := μ) (dst := dst)
        (f := fun i => (packed (fun j => pairKey radix (left j) (right j)) n i : ℤ)) hi')

def program : Program := [body]

theorem program_meets {inL inR n radix dst : ℕ} {μ : ℕ → ℤ}
    (left right : ℕ → ℕ) (hw : (lim.space : ℤ) ≤ lim.word)
    (hleft : inL+n ≤ dst) (hright : inR+n ≤ dst) (hdst : dst+n ≤ lim.space)
    (hword : (word radix n : ℤ) ≤ lim.word)
    (hreadL : ∀ i < n, μ (inL+i) = (left i : ℤ))
    (hreadR : ∀ i < n, μ (inR+i) = (right i : ℤ))
    (hboundL : ∀ i < n, left i < radix) (hboundR : ∀ i < n, right i < radix) :
    Meets lim program 0 d [inL,inR,n,radix,dst] μ (time n)
      (fun _ μ' => Seg μ' dst (codes (fun i => pairKey radix (left i) (right i)) n) ∧
        SameOutside μ μ' dst n) :=
  meets rfl left right hw hleft hright hdst hword hreadL hreadR hboundL hboundR

end ThreeSum.LightReportingPackKeys
end

section
/-! unit: Submission.ThreeSum.LightReportingSortedCatalog (from Submission/Submission/ThreeSum/LightReportingSortedCatalog.lean) -/

/-!
# Actual packed-key construction and sorted catalog index

The powers table supplies the physical mask radix. A linear pass retains the
original catalog index as a low digit, and the benchmark's verified merge
sort orders these records without changing their multiplicity or payload.
-/

namespace ThreeSum.LightReportingSortedCatalog

open Light ThreeSum.LightPascal ThreeSum.LightSubsetAddress ReportingHostPackedCatalog

variable {lim : Limits}

def body (pPowers pPack pSort : ℕ) : Stmt :=
  (Stmt.seq (
  .call pPowers [v 5,(Expr.op Op.add (v 0 ) ( k 1)),k 2] 6 ) (Stmt.seq (
  .set 7 (M ((Expr.op Op.add (v 5 ) ( v 0)))) ) (Stmt.seq (
  .call pPack [v 1,v 2,v 3,v 7,v 4] 8 ) (
  .call pSort [v 3,v 4,v 5] 0
))))

def program : Program :=
  [powTableBody,LightReportingPackKeys.body,sortBody 2 3 4 5,halfBody,mergeBody,copyBody,body 0 1 2]

def time (W n : ℕ) : ℕ := powTableTime (W+1)+LightReportingPackKeys.time n+sortTime n+120

def word (W n : ℕ) : ℕ := LightReportingPackKeys.word (2^W) n+2^(W+1)

theorem procs : MergeSort.Procs program 2 3 4 5 := ⟨rfl,rfl,rfl,rfl⟩

theorem program_meets {μ : ℕ → ℤ} {W inL inR n dst work d : ℕ}
    (left right : ℕ → ℕ) (hw : (lim.space : ℤ) ≤ lim.word)
    (hleft : inL+n ≤ dst) (hright : inR+n ≤ dst) (hdst : dst+n ≤ work)
    (hpowSpace : work+(W+1) ≤ lim.space) (hsortSpace : work+n ≤ lim.space)
    (hword : (word W n : ℤ) ≤ lim.word)
    (hreadL : ∀ i < n, μ (inL+i) = (left i : ℤ))
    (hreadR : ∀ i < n, μ (inR+i) = (right i : ℤ))
    (hboundL : ∀ i < n, left i < 2^W) (hboundR : ∀ i < n, right i < 2^W)
    (hd : d+Nat.clog 2 n+2 ≤ lim.depth) :
    Meets lim program 6 d [W,inL,inR,n,dst,work] μ (time W n)
      (fun _ μ' =>
        (∃ S : List ℤ, Seg μ' dst S ∧ S.Perm (codes (fun i => pairKey (2^W) (left i) (right i)) n) ∧
          S.Pairwise (· ≤ ·)) ∧ Kept μ μ' dst) := by
  have hpackWord : (LightReportingPackKeys.word (2^W) n : ℤ) ≤ lim.word :=
    (Int.ofNat_le.mpr (Nat.le_add_right _ _)).trans hword
  have hpowWord : ((2^(W+1) : ℕ) : ℤ) ≤ lim.word :=
    (Int.ofNat_le.mpr (Nat.le_add_left _ _)).trans hword
  have h1 : (1 : ℤ) ≤ lim.word := by
    have hh : 1 ≤ (2^(W+1) : ℕ) := Nat.one_le_iff_ne_zero.mpr (by positivity)
    exact (by exact_mod_cast hh : (1 : ℤ) ≤ ((2^(W+1) : ℕ) : ℤ)).trans hpowWord
  have hpowBound : ∀ j ≤ W+1, ((2^j : ℕ) : ℤ) ≤ lim.word := by
    intro j hj
    exact (Int.ofNat_le.mpr (Nat.pow_le_pow_right (by decide) hj)).trans hpowWord
  have h2 : (2 : ℤ) ≤ lim.word := by simpa using hpowBound 1 (by omega)
  apply Meets.of_body (p := 6) (by rfl : program[6]? = some (body 0 1 2))
  unfold body time
  have hp := powTable_meets (P := program) (p := 0) (μ := μ) (d := d+1)
    (dst := work) (L := W+1) (b := 2) rfl hw hpowSpace hpowBound
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      first
        | refine Ends.callToThen (hp _ (by omega)) ?_ ?_ ?_ ?_
        | refine Ends.callToThen hp ?_ ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, LightReportingPackKeys.time, sortTime, powTableTime, ]; first | omega | (ring_nf; omega)) | omega | (simp [LightReportingPackKeys.time, sortTime, powTableTime] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => omega
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, LightReportingPackKeys.time, sortTime, powTableTime] <;> omega)
      on_goal -1 => (rintro powRet μ₁ ⟨hpowers,hkeepPowers⟩; try with_unfolding_none refine Ends.skip ?_))
  have hradius := powers_of_segment hpowers W le_rfl
  have hradiusN : μ₁ (work+W) = ((2^W : ℕ) : ℤ) := by simpa using hradius
  have hradiusWord := hpowBound W (by omega)
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.setToThen (2^W : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hradius, hradiusN, LightReportingPackKeys.time, sortTime, powTableTime, ]; first | omega | (ring_nf; omega)) | omega | (simp [hradius, hradiusN, LightReportingPackKeys.time, sortTime, powTableTime] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, hradius, hradiusN, LightReportingPackKeys.time, sortTime, powTableTime] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
  have hreadL₁ : ∀ i < n, μ₁ (inL+i) = (left i : ℤ) := by
    intro i hi
    exact (hkeepPowers _ (Or.inl (by omega))).trans (hreadL i hi)
  have hreadR₁ : ∀ i < n, μ₁ (inR+i) = (right i : ℤ) := by
    intro i hi
    exact (hkeepPowers _ (Or.inl (by omega))).trans (hreadR i hi)
  have hpack := LightReportingPackKeys.meets (P := program) (p := 1) (d := d+1) (μ := μ₁)
    rfl left right hw hleft hright (hdst.trans (by omega)) hpackWord hreadL₁ hreadR₁ hboundL hboundR
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      first
        | refine Ends.callToThen (hpack _ (by omega)) ?_ ?_ ?_ ?_
        | refine Ends.callToThen hpack ?_ ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, LightReportingPackKeys.time, sortTime, powTableTime, ]; first | omega | (ring_nf; omega)) | omega | (simp [LightReportingPackKeys.time, sortTime, powTableTime] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => omega
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, LightReportingPackKeys.time, sortTime, powTableTime] <;> omega)
      on_goal -1 => (rintro packRet μ₂ ⟨hpacked,hkeepPack⟩; try with_unfolding_none refine Ends.skip ?_))
  have hsort := sort_meets (a := dst) (fr := work) procs hw h1 hpacked
    (by rw [codes_length]; exact hdst) (by rw [codes_length]; exact hsortSpace)
    (d+1) (by rw [codes_length]; omega)
  simp only [codes_length] at hsort
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      first
        | refine Ends.callToThen (hsort _ (by omega)) ?_ ?_ ?_ ?_
        | refine Ends.callToThen hsort ?_ ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, LightReportingPackKeys.time, sortTime, powTableTime, ]; first | omega | (ring_nf; omega)) | omega | (simp [LightReportingPackKeys.time, sortTime, powTableTime] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => omega
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, LightReportingPackKeys.time, sortTime, powTableTime] <;> omega)
      on_goal -1 => (rintro sortRet μ₃ ⟨⟨S,hseg,hperm,hordered⟩,hkeepSort⟩; try with_unfolding_none refine Ends.skip ?_))
  refine ⟨⟨S,hseg,hperm,hordered⟩,?_⟩
  intro i hi
  exact (hkeepSort _ ⟨by omega,Or.inl hi⟩).trans
    ((hkeepPack _ (Or.inl hi)).trans (hkeepPowers _ (Or.inl (by omega))))

theorem time_bound (W n : ℕ) : time W n ≤ 200*(W+1)+200*(n+1)*(Nat.clog 2 n+1) := by
  unfold time powTableTime LightReportingPackKeys.time sortTime
  have hh : n-1 ≤ n := Nat.sub_le _ _
  nlinarith

end ThreeSum.LightReportingSortedCatalog
end

section
/-! unit: Submission.ThreeSum.LightReportingCatalogIndex (from Submission/Submission/ThreeSum/LightReportingCatalogIndex.lean) -/

/-!
# Complete actual suffix catalog with a sorted physical lookup index

The returned header and both array addresses are obtained from the previous
actual constructor. The program then constructs the sorted packed index,
retaining every original box pointer and source/table cell.
-/

namespace ThreeSum.LightReportingCatalogIndex

open Light ThreeSum.SubsetAddress ThreeSum.LightPascal ThreeSum.LightSubsetAddress
open ReportingHostPrefixOrder ReportingHostSuffix LightReportingSuffixCatalog
open LightReportingPrefixCatalog

set_option maxHeartbeats 1500000
set_option maxRecDepth 8000

variable {lim : Limits}

def body (pCatalog pIndex : ℕ) : Stmt :=
  (Stmt.seq (
  .call pCatalog [v 0,v 1,v 2,v 3,v 4,v 5,v 6,v 7,v 8,v 9,v 10,v 11,v 12,v 13,
    v 14,v 15,v 16,v 17,v 18,v 19] 21 ) (Stmt.seq (
  .set 22 (M (v 21)) ) (Stmt.seq (
  .set 23 ((Expr.op Op.sub (v 21 ) ( v 14))) ) (Stmt.seq (
  .set 24 ((Expr.op Op.add (Expr.op Op.add (v 15 ) ( v 23 )) ( k 1))) ) (Stmt.seq (
  .set 25 ((Expr.op Op.add (v 21 ) ( k 1))) ) (Stmt.seq (
  .call pIndex [v 0,v 25,v 24,v 22,v 20,v 19] 26 ) (
  .set 0 (v 21)
)))))))

def program : Program :=
  ReportingHostRelocation.program LightReportingPrefixCatalog.program LightReportingSortedCatalog.program ++
    [body 43 50]

def time (h J k boxCut : ℕ) : ℕ := LightReportingPrefixCatalog.time h J k boxCut+
  LightReportingSortedCatalog.time (J*(512*h)) (count h k)+250

theorem program_meets {μ : ℕ → ℤ}
    {h J k cut boxCut baseL baseR srcS pairL pairR stageL stageR ptrBase boxBase maskBase indexBase work B D d : ℕ}
    (hk : k ≤ J) (f g : Finset (Fin (J*(512*h))) → ℤ)
    (hw : (lim.space : ℤ) ≤ lim.word)
    (hcut : cut ≤ J*(512*h)) (hboxCut : boxCut ≤ (J-k)*(512*h))
    (hdataL : baseL+(J*(512*h)+1)*downsetCap (J*(512*h)) cut ≤ srcS)
    (hdataR : baseR+(J*(512*h)+1)*downsetCap (J*(512*h)) cut ≤ srcS)
    (hS : srcS+(512*h).choose h ≤ pairL)
    (hL : pairL+LightReportingPrefixArrays.localCount (512*h) h ≤ pairR)
    (hR : pairR+LightReportingPrefixArrays.localCount (512*h) h ≤ stageL)
    (hstageL : LightRadixKeys.space stageL (LightReportingPrefixArrays.localCount (512*h) h) k ≤ stageR)
    (hstageR : LightRadixKeys.space stageR (LightReportingPrefixArrays.localCount (512*h) h) k ≤ ptrBase)
    (hptr : ptrBase+count h k ≤ boxBase)
    (hbox : boxBase+count h k*stride ((J-k)*(512*h)) boxCut ≤ maskBase)
    (hmasks : maskBase+downsetCap ((J-k)*(512*h)) boxCut ≤ work)
    (hindex : maskBase ≤ indexBase) (hindexEnd : indexBase+count h k ≤ work)
    (hpairSpace : work+2*(512*h)+2 ≤ lim.space)
    (hspace : work+1+tableSize (J*(512*h))+(J*(512*h)+1) ≤ lim.space)
    (hsortSpace : work+count h k ≤ lim.space)
    (hpowWord : ((2^(512*h+1) : ℕ) : ℤ) ≤ lim.word)
    (hkeysWord : (LightRadixKeys.word (2^(512*h)) (2^(512*h)) k : ℤ) ≤ lim.word)
    (hword : (((J*(512*h)+1)*2^(J*(512*h)+1) : ℕ) : ℤ) ≤ lim.word)
    (hindexWord : (LightReportingSortedCatalog.word (J*(512*h)) (count h k) : ℤ) ≤ lim.word)
    (hvalueWord : ((2^((J-k)*(512*h))*
      ((2^((J-k)*(512*h))*B)*(2^((J-k)*(512*h))*D)) : ℕ) : ℤ) ≤ lim.word)
    (hpre : k*h+boxCut ≤ cut)
    (hf : ∀ S, S.card ≤ cut → |f S| ≤ B) (hg : ∀ S, S.card ≤ cut → |g S| ≤ D)
    (hstoredL : LightZetaStages.StoredThrough μ baseL cut f (J*(512*h)))
    (hstoredR : LightZetaStages.StoredThrough μ baseR cut g (J*(512*h)))
    (hdPair : d+512*h+k+6 ≤ lim.depth) (hd : d+J*(512*h)+15 ≤ lim.depth)
    (hdSort : d+Nat.clog 2 (count h k)+3 ≤ lim.depth) :
    Meets lim program 51 d
      [J*(512*h),cut,boxCut,(J-k)*(512*h),(J-k)*(512*h),k*(512*h),baseL,baseR,
        512*h,h,k,srcS,pairL,pairR,stageL,stageR,ptrBase,boxBase,maskBase,work,indexBase]
      μ (time h J k boxCut)
      (fun r μ' =>
        r = (stageL+LightRadixKeys.offset (LightReportingPrefixArrays.localCount (512*h) h) k : ℕ) ∧
        μ' (stageL+LightRadixKeys.offset (LightReportingPrefixArrays.localCount (512*h) h) k) = (count h k : ℤ) ∧
        SegN μ' ptrBase (List.ofFn fun i : Fin (count h k) =>
          boxBase+i.val*stride ((J-k)*(512*h)) boxCut) ∧
        (∀ i < count h k, LightBoxStages.StoredThrough μ'
          (boxBase+i*stride ((J-k)*(512*h)) boxCut) boxCut
          (leafWeight (block_fit hk) f g ((J-k)*(512*h)) (preL h J k i) (preR h J k i))
          ((J-k)*(512*h))) ∧
        LightZetaStages.StoredThrough μ' baseL cut f (J*(512*h)) ∧
        LightZetaStages.StoredThrough μ' baseR cut g (J*(512*h)) ∧
        (∃ S : List ℤ, Seg μ' indexBase S ∧
          S.Perm (ReportingHostPackedCatalog.codes (ReportingHostPackedCatalog.prefixKey h J k) (count h k)) ∧
          S.Pairwise (· ≤ ·)) ∧
        Kept μ μ' srcS) := by
  have hn := count_pos h k
  have hstageOrder : stageL ≤ stageR := by unfold LightRadixKeys.space at hstageL; omega
  have hptrOrder : stageR ≤ ptrBase := by unfold LightRadixKeys.space at hstageR; omega
  have hprefixEndL : stageL+LightRadixKeys.offset (LightReportingPrefixArrays.localCount (512*h) h) k+1+
      count h k ≤ ptrBase := hstageL.trans hptrOrder
  have hprefixEndR : stageR+LightRadixKeys.offset (LightReportingPrefixArrays.localCount (512*h) h) k+1+
      count h k ≤ ptrBase := hstageR
  apply Meets.of_body (p := 51) (by rfl : program[51]? = some (body 43 50))
  unfold body time
  have hc := ((LightReportingPrefixCatalog.program_meets (d := d+1) (μ := μ)
    hk f g hw hcut hboxCut hdataL hdataR hS hL hR hstageL hstageR hptr hbox hmasks
    hpairSpace hspace hpowWord hkeysWord hword hvalueWord hpre hf hg hstoredL hstoredR (by omega) (by omega)).append
    (LightReportingSortedCatalog.program.map
      (ReportingHostRelocation.relocate LightReportingPrefixCatalog.program.length))).append [body 43 50]
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      first
        | refine Ends.callToThen (hc _ (by omega)) ?_ ?_ ?_ ?_
        | refine Ends.callToThen hc ?_ ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, LightReportingPrefixCatalog.time, LightReportingSortedCatalog.time, ]; first | omega | (ring_nf; omega)) | omega | (simp [LightReportingPrefixCatalog.time, LightReportingSortedCatalog.time] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => omega
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, LightReportingPrefixCatalog.time, LightReportingSortedCatalog.time] <;> omega)
      on_goal -1 => (rintro head μ₁ ⟨hhead,hptrs,hboxes,hsourceL,hsourceR,hcount,hleft,hright,hkeepCatalog⟩; try with_unfolding_none refine Ends.skip ?_))
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.setToThen (count h k : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hhead, hcount, LightReportingPrefixCatalog.time, LightReportingSortedCatalog.time, ]; first | omega | (ring_nf; omega)) | omega | (simp [hhead, hcount, LightReportingPrefixCatalog.time, LightReportingSortedCatalog.time] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, hhead, hcount, LightReportingPrefixCatalog.time, LightReportingSortedCatalog.time] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.setToThen (LightRadixKeys.offset (LightReportingPrefixArrays.localCount (512*h) h) k : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hhead, LightReportingPrefixCatalog.time, LightReportingSortedCatalog.time, ]; first | omega | (ring_nf; omega)) | omega | (simp [hhead, LightReportingPrefixCatalog.time, LightReportingSortedCatalog.time] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, hhead, LightReportingPrefixCatalog.time, LightReportingSortedCatalog.time] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.setToThen (stageR+LightRadixKeys.offset (LightReportingPrefixArrays.localCount (512*h) h) k+1 : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, LightReportingPrefixCatalog.time, LightReportingSortedCatalog.time, ]; first | omega | (ring_nf; omega)) | omega | (simp [LightReportingPrefixCatalog.time, LightReportingSortedCatalog.time] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, LightReportingPrefixCatalog.time, LightReportingSortedCatalog.time] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.setToThen (stageL+LightRadixKeys.offset (LightReportingPrefixArrays.localCount (512*h) h) k+1 : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hhead, LightReportingPrefixCatalog.time, LightReportingSortedCatalog.time, ]; first | omega | (ring_nf; omega)) | omega | (simp [hhead, LightReportingPrefixCatalog.time, LightReportingSortedCatalog.time] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, hhead, LightReportingPrefixCatalog.time, LightReportingSortedCatalog.time] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
  have hs := (ReportingHostRelocation.meets
    (LightReportingSortedCatalog.program_meets (d := d+1) (μ := μ₁)
      (fun i => subsetMask (preL h J k i)) (fun i => subsetMask (preR h J k i)) hw
      (hprefixEndL.trans (by omega)) (hprefixEndR.trans (by omega)) hindexEnd (by omega)
      hsortSpace hindexWord hleft hright
      (fun i _ => (subsetMask_isMask (preL h J k i)).1)
      (fun i _ => (subsetMask_isMask (preR h J k i)).1) (by omega))
    LightReportingPrefixCatalog.program).append [body 43 50]
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      first
        | refine Ends.callToThen (hs _ (by omega)) ?_ ?_ ?_ ?_
        | refine Ends.callToThen hs ?_ ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, LightReportingPrefixCatalog.time, LightReportingSortedCatalog.time, ]; first | omega | (ring_nf; omega)) | omega | (simp [LightReportingPrefixCatalog.time, LightReportingSortedCatalog.time] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => omega
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, LightReportingPrefixCatalog.time, LightReportingSortedCatalog.time] <;> omega)
      on_goal -1 => (rintro result μ₂ ⟨hindexData,hkeepIndex⟩; try with_unfolding_none refine Ends.skip ?_))
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.setToThen (stageL+LightRadixKeys.offset (LightReportingPrefixArrays.localCount (512*h) h) k : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hhead, LightReportingPrefixCatalog.time, LightReportingSortedCatalog.time, ]; first | omega | (ring_nf; omega)) | omega | (simp [hhead, LightReportingPrefixCatalog.time, LightReportingSortedCatalog.time] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, hhead, LightReportingPrefixCatalog.time, LightReportingSortedCatalog.time] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
  refine ⟨by simp,?_,?_,?_,?_,?_,hindexData,?_⟩
  · exact (hkeepIndex _ (by omega)).trans hcount
  · intro i hi
    change μ₂ (ptrBase+i) = _
    rw [hkeepIndex _ (by simpa only [List.length_ofFn,List.length_map] using
      (show ptrBase+i < indexBase by
        have hi' : i < count h k := by simpa only [List.length_ofFn,List.length_map] using hi
        omega))]
    exact hptrs i hi
  · intro i hi
    have hmul := Nat.mul_le_mul_right (stride ((J-k)*(512*h)) boxCut) (show i+1 ≤ count h k by omega)
    have hmul' : i*stride ((J-k)*(512*h)) boxCut+stride ((J-k)*(512*h)) boxCut ≤
        count h k*stride ((J-k)*(512*h)) boxCut := by simpa only [Nat.add_mul,Nat.one_mul] using hmul
    have hEnd : boxBase+i*stride ((J-k)*(512*h)) boxCut+
        (((J-k)*(512*h)+1)*downsetCap ((J-k)*(512*h)) boxCut) ≤ indexBase := by
      change boxBase+i*stride ((J-k)*(512*h)) boxCut+stride ((J-k)*(512*h)) boxCut ≤ indexBase
      omega
    exact ReportingHostQueryBounds.boxStored_of_on (hboxes i hi)
      (by intro a _ ha; exact hkeepIndex a (ha.trans_le hEnd))
  · exact LightSignedLeafBatch.storedThrough_of_on hsourceL
      (by intro i _ hi; exact hkeepIndex i (by omega))
  · exact LightSignedLeafBatch.storedThrough_of_on hsourceR
      (by intro i _ hi; exact hkeepIndex i (by omega))
  · intro i hi
    exact (hkeepIndex i (by omega)).trans (hkeepCatalog i hi)

end ThreeSum.LightReportingCatalogIndex
end

section
/-! unit: Submission.ThreeSum.LightReportingSuffixSum (from Submission/Submission/ThreeSum/LightReportingSuffixSum.lean) -/

/-! # Explicit local suffix leaves evaluated by actual global source reads -/

namespace ThreeSum.LightReportingSuffixSum

open Light ThreeSum.SubsetAddress ThreeSum.LightPascal ThreeSum.LightSubsetAddress
open ReportingHostSuffix

variable {lim : Limits} {P : Program}

def term {W V offset : ℕ} (hfit : offset+V ≤ W) (Q : Finset (Fin V))
    (preL preR : Finset (Fin W)) (f g : Finset (Fin W) → ℤ)
    (stage : ℕ) (U : Finset (Fin V)) : ℤ := leafWeight hfit f g stage preL preR (Q \ U)

def partialSum {W V offset : ℕ} (hfit : offset+V ≤ W) (Q : Finset (Fin V))
    (preL preR : Finset (Fin W)) (f g : Finset (Fin W) → ℤ)
    (stage : ℕ) (missing : List (Finset (Fin V))) (j : ℕ) : ℤ :=
  ((missing.map (term hfit Q preL preR f g stage)).take j).sum

theorem partialSum_succ {W V offset : ℕ} (hfit : offset+V ≤ W) (Q : Finset (Fin V))
    (preL preR : Finset (Fin W)) (f g : Finset (Fin W) → ℤ)
    (stage : ℕ) (missing : List (Finset (Fin V))) {j : ℕ} (hj : j < missing.length) :
    partialSum hfit Q preL preR f g stage missing (j+1) =
      partialSum hfit Q preL preR f g stage missing j+term hfit Q preL preR f g stage missing[j] := by
  unfold partialSum
  rw [List.sum_take_succ _ _ (by simpa using hj),List.getElem_map]

@[simp] theorem partialSum_length {W V offset : ℕ} (hfit : offset+V ≤ W) (Q : Finset (Fin V))
    (preL preR : Finset (Fin W)) (f g : Finset (Fin W) → ℤ)
    (stage : ℕ) (missing : List (Finset (Fin V))) :
    partialSum hfit Q preL preR f g stage missing missing.length =
      (missing.map (term hfit Q preL preR f g stage)).sum := by
  unfold partialSum
  have he : missing.length = (missing.map (term hfit Q preL preR f g stage)).length :=
    (List.length_map _).symm
  rw [he,List.take_length]

def roundBody (pLeaf : ℕ) : Stmt :=
  (Stmt.seq (
  .set 19 ((Expr.op Op.mul (((Expr.op Op.sub (v 10 ) ( M ((Expr.op Op.add (v 13 ) ( v 18)))))) ) ( v 8))) ) (Stmt.seq (
  .call pLeaf [v 0,v 1,v 2,v 3,v 4,v 5,v 6,(Expr.op Op.sub (v 9 ) ( v 11)),v 19,v 14,v 15,v 16] 20 ) (
  .set 17 ((Expr.op Op.add (v 17 ) ( v 20)))
)))

def body (pLeaf : ℕ) : Stmt :=
  (Stmt.seq (
  .set 17 (k 0) ) (Stmt.seq (
  .for 18 (v 12) (roundBody pLeaf) ) (
  .set 0 (v 17)
)))

def time (W n : ℕ) : ℕ := n*(LightSignedLeafGeneral.time W+100)+40

def Inv {W V offset : ℕ} (hfit : offset+V ≤ W) (μ : ℕ → ℤ)
    (Q : Finset (Fin V)) (preL preR : Finset (Fin W)) (f g : Finset (Fin W) → ℤ)
    (stage : ℕ) (missing : List (Finset (Fin V)))
    (cut t maskBase baseL baseR work j : ℕ) (σ : State) : Prop :=
  ∃ (mask r : ℤ) (μ' : ℕ → ℤ),
    σ = ⟨frame [W,cut,stage,preL.card,subsetMask preL,preR.card,subsetMask preR,
      V,2^offset,Q.card,subsetMask Q,t,missing.length,maskBase,baseL,baseR,work,
      partialSum hfit Q preL preR f g stage missing j,j,mask,r],μ'⟩ ∧ Kept μ μ' work

theorem meets {pMain pLeaf pAddress : ℕ}
    (hmain : P[pMain]? = some (body pLeaf)) (C : LightSignedLeafCell.Procs P pLeaf pAddress)
    {μ : ℕ → ℤ} {W V offset cut stage t maskBase baseL baseR work B D d : ℕ}
    (hfit : offset+V ≤ W) (Q : Finset (Fin V)) (preL preR : Finset (Fin W))
    (missing : List (Finset (Fin V))) (f g : Finset (Fin W) → ℤ)
    (hw : (lim.space : ℤ) ≤ lim.word) (hcut : cut ≤ W) (hstage : stage ≤ W)
    (hdataL : baseL+(W+1)*downsetCap W cut ≤ work)
    (hdataR : baseR+(W+1)*downsetCap W cut ≤ work)
    (hmasks : maskBase+missing.length ≤ work)
    (hspace : work+1+tableSize W+(W+1) ≤ lim.space)
    (hword : (((W+1)*2^(W+1) : ℕ) : ℤ) ≤ lim.word)
    (hproductWord : (((2^stage*B)*(2^stage*D) : ℕ) : ℤ) ≤ lim.word)
    (haccWord : ((missing.length*((2^stage*B)*(2^stage*D)) : ℕ) : ℤ) ≤ lim.word)
    (hcardL : (preL ∪ liftSet hfit Q).card ≤ cut)
    (hcardR : (preR ∪ liftSet hfit Q).card ≤ cut)
    (hf : ∀ T, T.card ≤ cut → |f T| ≤ B)
    (hg : ∀ T, T.card ≤ cut → |g T| ≤ D)
    (hvalid : ∀ U ∈ missing, U ⊆ Q ∧ U.card = t)
    (hstoredL : LightZetaStages.StoredThrough μ baseL cut f W)
    (hstoredR : LightZetaStages.StoredThrough μ baseR cut g W)
    (hseg : SegN μ maskBase (missing.map subsetMask))
    (hd : d+W+7 ≤ lim.depth) :
    Meets lim P pMain d
      [W,cut,stage,preL.card,subsetMask preL,preR.card,subsetMask preR,V,2^offset,
        Q.card,subsetMask Q,t,missing.length,maskBase,baseL,baseR,work] μ (time W missing.length)
      (fun r μ' => r = (missing.map (term hfit Q preL preR f g stage)).sum ∧ Kept μ μ' work) := by
  have hQcard : Q.card ≤ V := by simpa using Finset.card_le_univ Q
  have hMaskWord (S : Finset (Fin W)) : (subsetMask S : ℤ) ≤ lim.word := by
    have hp : subsetMask S ≤ (W+1)*2^(W+1) :=
      (Nat.le_of_lt (subsetMask_isMask S).1).trans
        ((Nat.pow_le_pow_right (by decide) (by omega)).trans (Nat.le_mul_of_pos_left _ (by omega)))
    exact (by exact_mod_cast hp : (subsetMask S : ℤ) ≤ (((W+1)*2^(W+1) : ℕ) : ℤ)).trans hword
  have hLocalMaskWord (S : Finset (Fin V)) : (subsetMask S : ℤ) ≤ lim.word := by
    have hp : subsetMask S ≤ (V+1)*2^(V+1) :=
      (Nat.le_of_lt (subsetMask_isMask S).1).trans
        ((Nat.pow_le_pow_right (by decide) (by omega)).trans (Nat.le_mul_of_pos_left _ (by omega)))
    exact (by exact_mod_cast hp : (subsetMask S : ℤ) ≤ (((V+1)*2^(V+1) : ℕ) : ℤ)).trans
      (LightReportingSuffixCell.small_word (by omega : V ≤ W) hword)
  have hQmask := hLocalMaskWord Q
  have hflagsL (U : Finset (Fin V)) : (preL ∪ liftSet hfit (Q \ U)).card ≤ cut :=
    (Finset.card_le_card (Finset.union_subset_union (Finset.Subset.refl preL)
      ((liftSet_subset hfit _ _).mpr Finset.sdiff_subset))).trans hcardL
  have hflagsR (U : Finset (Fin V)) : (preR ∪ liftSet hfit (Q \ U)).card ≤ cut :=
    (Finset.card_le_card (Finset.union_subset_union (Finset.Subset.refl preR)
      ((liftSet_subset hfit _ _).mpr Finset.sdiff_subset))).trans hcardR
  have htermBound : ∀ U ∈ missing, |term hfit Q preL preR f g stage U| ≤
      (((2^stage*B)*(2^stage*D) : ℕ) : ℤ) := by
    intro U _
    exact leafWeight_abs_le hfit f g preL preR _ hstage (hflagsL U) (hflagsR U) hf hg
  have hacc (j : ℕ) : |partialSum hfit Q preL preR f g stage missing j| ≤ lim.word := by
    have hh := List.abs_sum_take_map_le missing (term hfit Q preL preR f g stage) htermBound j
    exact hh.trans (by simpa only [Nat.cast_mul] using haccWord)
  apply Meets.of_body hmain
  unfold body time
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.setToThen (0 : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
  refine Ends.pieceThen (Ends.for
    (T := missing.length*(LightSignedLeafGeneral.time W+90)+20)
    (Q := Inv hfit μ Q preL preR f g stage missing cut t maskBase baseL baseR work missing.length)
    (Inv hfit μ Q preL preR f g stage missing cut t maskBase baseL baseR work)
    missing.length (LightSignedLeafGeneral.time W+80) ?start ?round ?done ?bound (hT := by (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega))))) ?after
  case start =>
    refine ⟨0,0,μ,?_,SameOn.refl⟩
    simp [update_frame_setLocal,partialSum]
    change frame [(W : ℤ),cut,stage,preL.card,subsetMask preL,preR.card,subsetMask preR,
      V,2^offset,Q.card,subsetMask Q,t,missing.length,maskBase,baseL,baseR,work,0,0] =
      frame ([(W : ℤ),cut,stage,preL.card,subsetMask preL,preR.card,subsetMask preR,
      V,2^offset,Q.card,subsetMask Q,t,missing.length,maskBase,baseL,baseR,work,0,0] ++ [0,0])
    exact (frame_append_zeros _ 2).symm
  case round =>
    rintro j _ hj _ ⟨mask,r,μ',rfl,hkeep⟩
    let U := missing[j]
    have hu := hvalid U (List.getElem_mem hj)
    have hstoredL' := LightSignedLeafBatch.storedThrough_of_on hstoredL
      (by intro i _ hi; exact hkeep i (hi.trans_le hdataL))
    have hstoredR' := LightSignedLeafBatch.storedThrough_of_on hstoredR
      (by intro i _ hi; exact hkeep i (hi.trans_le hdataR))
    have hmask : μ' (maskBase+j) = (subsetMask U : ℤ) := by
      have hr := hseg.getElem (by simpa using hj)
      simp only [List.getElem_map] at hr
      exact (hkeep _ (by omega)).trans hr
    have hcard : (Q \ U).card = Q.card-t := by rw [Finset.card_sdiff_of_subset hu.1,hu.2]
    have hmaskSub := MaskDifference.subsetMask_sdiff_int Q U hu.1
    have hcardInt : (Q.card : ℤ)-(t : ℤ) = ((Q \ U).card : ℤ) := by
      rw [hcard,Int.ofNat_sub (by rw [← hu.2]; exact Finset.card_le_card hu.1)]
    have hscaled : ((subsetMask Q : ℤ)-(subsetMask U : ℤ))*(2 : ℤ)^offset =
        (subsetMask (liftSet hfit (Q \ U)) : ℤ) := by
      rw [hmaskSub,liftSet_mask_int]
      push_cast
      ring
    have hlocalWord := hLocalMaskWord (Q \ U)
    have hScaledBounds : -lim.word ≤
        ((subsetMask Q : ℤ)-(subsetMask U : ℤ))*(2 : ℤ)^offset ∧
        ((subsetMask Q : ℤ)-(subsetMask U : ℤ))*(2 : ℤ)^offset ≤ lim.word := by
      rw [hscaled]
      have := hMaskWord (liftSet hfit (Q \ U))
      have := Int.natCast_nonneg (subsetMask (liftSet hfit (Q \ U)))
      omega
    unfold roundBody
    (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.setToThen (subsetMask (liftSet hfit (Q \ U)) : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hmask, hscaled, LightSignedLeafGeneral.time, ]; first | omega | (ring_nf; omega)) | omega | (simp [hmask, hscaled, LightSignedLeafGeneral.time] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, hmask, hscaled, LightSignedLeafGeneral.time] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
    have hc := LightSignedLeafGeneral.meets (d := d+1)
      C.leaf C.union C.lookup C.sign C.size C.address C.setup C.offset C.erase
      preL preR (liftSet hfit (Q \ U)) f g hw hcut hstage hdataL hdataR hspace hword hproductWord
      (hflagsL U) (hflagsR U) hf hg hstoredL' hstoredR' (by omega)
    rw [liftSet_card] at hc
    (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      first
        | refine Ends.callToThen (hc _ (by omega)) ?_ ?_ ?_ ?_
        | refine Ends.callToThen hc ?_ ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hcardInt, LightSignedLeafGeneral.time, ]; first | omega | (ring_nf; omega)) | omega | (simp [hcardInt, LightSignedLeafGeneral.time] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => omega
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, hcardInt, LightSignedLeafGeneral.time] <;> omega)
      on_goal -1 => (rintro res μ₁ ⟨hres,hnewKeep⟩; try with_unfolding_none refine Ends.skip ?_))
    have hnext := abs_le.mp (hacc (j+1))
    have hsum : partialSum hfit Q preL preR f g stage missing j+term hfit Q preL preR f g stage U =
        partialSum hfit Q preL preR f g stage missing (j+1) :=
      (partialSum_succ hfit Q preL preR f g stage missing hj).symm
    have hres' : res = term hfit Q preL preR f g stage U := hres
    (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.setToThen (partialSum hfit Q preL preR f g stage missing (j+1)) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hres', hsum, LightSignedLeafGeneral.time, ]; first | omega | (ring_nf; omega)) | omega | (simp [hres', hsum, LightSignedLeafGeneral.time] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, hres', hsum, LightSignedLeafGeneral.time] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
    refine ⟨by simp,(subsetMask (liftSet hfit (Q \ U)) : ℤ),res,μ₁,?_,hkeep.trans hnewKeep⟩
    simp [update_frame_setLocal]
  case done =>
    intro σ _ h
    exact h
  case bound =>
    rintro j _ hj _ ⟨mask,r,μ',rfl,_⟩
    ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
  case after =>
    rintro _ ⟨mask,r,μ',rfl,hkeep⟩
    have ha := abs_le.mp (hacc missing.length)
    (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.setToThen ((missing.map (term hfit Q preL preR f g stage)).sum) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, partialSum_length, ]; first | omega | (ring_nf; omega)) | omega | (simp [partialSum_length] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, partialSum_length] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
    exact ⟨by simp,hkeep⟩

theorem time_bound (W n : ℕ) : time W n ≤ 8000*(W+1)^2*(n+1) := by
  have ht := LightSignedLeafGeneral.time_bound W
  have hp : 1 ≤ (W+1)^2 := Nat.one_le_pow' 2 W
  unfold time
  nlinarith

end ThreeSum.LightReportingSuffixSum
end

section
/-! unit: Submission.ThreeSum.LightReportingSuffixExplicit (from Submission/Submission/ThreeSum/LightReportingSuffixExplicit.lean) -/

/-! # Actual output-sensitive enumeration and evaluation of explicit local suffix leaves -/

namespace ThreeSum.LightReportingSuffixExplicit

open Light ThreeSum.SubsetAddress ThreeSum.LightPascal ThreeSum.LightSubsetAddress
open QueryCoordinates ReportingHostSuffix

variable {lim : Limits} {P : Program}

structure Procs (P : Program) (pEnum pSum : ℕ) where
  (pWeights pCore pLeaf pAddress : ℕ)
  leafProcs : LightSignedLeafCell.Procs P pLeaf pAddress
  enumerate : P[pEnum]? = some (LightQueryEnumeration.body pWeights pCore)
  weights : P[pWeights]? = some (LightQueryWeights.body leafProcs.pPowers leafProcs.pErase)
  core : P[pCore]? = some (LightSubsetEnumeration.body pCore)
  sum : P[pSum]? = some (LightReportingSuffixSum.body pLeaf)

def roundBody (pEnum pSum : ℕ) : Stmt :=
  (Stmt.seq (
  .call pEnum [v 7,v 10,v 17,v 14,v 15] 18 ) (Stmt.seq (
  .call pSum [v 0,v 1,v 2,v 3,v 4,v 5,v 6,v 7,v 8,v 9,v 10,v 17,v 18,v 14,v 12,v 13,v 15] 19 ) (
  .set 16 ((Expr.op Op.add (v 16 ) ( v 19)))
)))

def body (pEnum pSum : ℕ) : Stmt :=
  (Stmt.seq (
  .set 16 (k 0) ) (Stmt.seq (
  .for 17 (v 11) (roundBody pEnum pSum) ) (
  .set 0 (v 16)
)))

def roundTime (W c t : ℕ) : ℕ := 10500*(W+1)^2*(layerOffset c t+1)
def time (W c t : ℕ) : ℕ := t*(roundTime W c t+30)+40

def Inv {W V offset : ℕ} (hfit : offset+V ≤ W) (μ : ℕ → ℤ) (Q : Finset (Fin V))
    (preL preR : Finset (Fin W)) (f g : Finset (Fin W) → ℤ)
    (stage cut t baseL baseR maskBase work j : ℕ) (σ : State) : Prop :=
  ∃ (count r : ℤ) (μ' : ℕ → ℤ),
    σ = ⟨frame [W,cut,stage,preL.card,subsetMask preL,preR.card,subsetMask preR,V,2^offset,
      Q.card,subsetMask Q,t,baseL,baseR,maskBase,work,
      ExplicitLayers.valueSum Q (leafWeight hfit f g stage preL preR) j,j,count,r],μ'⟩ ∧
      KeptBut μ μ' work maskBase (layerOffset Q.card t)

theorem meets {pMain pEnum pSum : ℕ}
    (hmain : P[pMain]? = some (body pEnum pSum)) (C : Procs P pEnum pSum)
    {μ : ℕ → ℤ} {W V offset cut stage t maskBase baseL baseR work B D d : ℕ}
    (hfit : offset+V ≤ W) (Q : Finset (Fin V)) (preL preR : Finset (Fin W))
    (f g : Finset (Fin W) → ℤ)
    (hw : (lim.space : ℤ) ≤ lim.word) (hcut : cut ≤ W) (hstage : stage ≤ W)
    (hdataL : baseL+(W+1)*downsetCap W cut ≤ maskBase)
    (hdataR : baseR+(W+1)*downsetCap W cut ≤ maskBase)
    (hmasks : maskBase+layerOffset Q.card t ≤ work)
    (hspace : work+1+tableSize W+(W+1) ≤ lim.space)
    (hword : (((W+1)*2^(W+1) : ℕ) : ℤ) ≤ lim.word)
    (haccWord : (((layerOffset Q.card t+1)*((2^stage*B)*(2^stage*D)) : ℕ) : ℤ) ≤ lim.word)
    (ht : t ≤ Q.card+1)
    (hcardL : (preL ∪ liftSet hfit Q).card ≤ cut)
    (hcardR : (preR ∪ liftSet hfit Q).card ≤ cut)
    (hf : ∀ T, T.card ≤ cut → |f T| ≤ B)
    (hg : ∀ T, T.card ≤ cut → |g T| ≤ D)
    (hstoredL : LightZetaStages.StoredThrough μ baseL cut f W)
    (hstoredR : LightZetaStages.StoredThrough μ baseR cut g W)
    (hd : d+W+8 ≤ lim.depth) :
    Meets lim P pMain d
      [W,cut,stage,preL.card,subsetMask preL,preR.card,subsetMask preR,V,2^offset,
        Q.card,subsetMask Q,t,baseL,baseR,maskBase,work] μ (time W Q.card t)
      (fun r μ' => r = ExplicitLayers.valueSum Q (leafWeight hfit f g stage preL preR) t ∧
        KeptBut μ μ' work maskBase (layerOffset Q.card t)) := by
  have hV : V ≤ W := by omega
  have hQcard : Q.card ≤ V := by simpa using Finset.card_le_univ Q
  have henumSpace : work+(2*V+2) ≤ lim.space := by
    unfold tableSize at hspace
    nlinarith [Nat.pow_le_pow_left (Nat.succ_le_succ hV) 2]
  have henumWord : ((2^(V+1) : ℕ) : ℤ) ≤ lim.word := by
    have hh : (2^(V+1) : ℕ) ≤ (W+1)*2^(W+1) :=
      (Nat.pow_le_pow_right (by decide : 1 ≤ (2 : ℕ)) (by omega)).trans
        (Nat.le_mul_of_pos_left _ (by omega))
    exact (by exact_mod_cast hh : ((2^(V+1) : ℕ) : ℤ) ≤ (((W+1)*2^(W+1) : ℕ) : ℤ)).trans hword
  have hproductWord : (((2^stage*B)*(2^stage*D) : ℕ) : ℤ) ≤ lim.word := by
    have hh := Nat.le_mul_of_pos_left ((2^stage*B)*(2^stage*D)) (by omega : 0 < layerOffset Q.card t+1)
    exact (by exact_mod_cast hh : (((2^stage*B)*(2^stage*D) : ℕ) : ℤ) ≤
      (((layerOffset Q.card t+1)*((2^stage*B)*(2^stage*D)) : ℕ) : ℤ)).trans haccWord
  have hweight (S : Finset (Fin V)) (hS : S ⊆ Q) :
      |leafWeight hfit f g stage preL preR S| ≤ (((2^stage*B)*(2^stage*D) : ℕ) : ℤ) :=
    leafWeight_abs_le hfit f g preL preR S hstage
      ((Finset.card_le_card (Finset.union_subset_union (Finset.Subset.refl preL)
        ((liftSet_subset hfit _ _).mpr hS))).trans hcardL)
      ((Finset.card_le_card (Finset.union_subset_union (Finset.Subset.refl preR)
        ((liftSet_subset hfit _ _).mpr hS))).trans hcardR) hf hg
  have hacc (j : ℕ) (hj : j ≤ t) :
      |ExplicitLayers.valueSum Q (leafWeight hfit f g stage preL preR) j| ≤ lim.word := by
    have hh := ExplicitLayers.valueSum_abs_le Q (leafWeight hfit f g stage preL preR) j hweight
    have hn : layerOffset Q.card j*((2^stage*B)*(2^stage*D)) ≤
        (layerOffset Q.card t+1)*((2^stage*B)*(2^stage*D)) :=
      Nat.mul_le_mul_right _ ((layerOffset_mono Q.card hj).trans (Nat.le_succ _))
    have hz : ((layerOffset Q.card j*((2^stage*B)*(2^stage*D)) : ℕ) : ℤ) ≤
        (((layerOffset Q.card t+1)*((2^stage*B)*(2^stage*D)) : ℕ) : ℤ) := by exact_mod_cast hn
    exact hh.trans (hz.trans haccWord)
  apply Meets.of_body hmain
  unfold body time
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.setToThen (0 : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
  refine Ends.pieceThen (Ends.for
    (T := t*(roundTime W Q.card t+20)+20)
    (Q := Inv hfit μ Q preL preR f g stage cut t baseL baseR maskBase work t)
    (Inv hfit μ Q preL preR f g stage cut t baseL baseR maskBase work)
    t (roundTime W Q.card t) ?start ?round ?done ?bound (hT := by (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega))))) ?after
  case start =>
    refine ⟨0,0,μ,?_,SameOn.refl⟩
    simp [update_frame_setLocal]
    change frame [(W : ℤ),cut,stage,preL.card,subsetMask preL,preR.card,subsetMask preR,V,2^offset,
      Q.card,subsetMask Q,t,baseL,baseR,maskBase,work,0,0] =
      frame ([(W : ℤ),cut,stage,preL.card,subsetMask preL,preR.card,subsetMask preR,V,2^offset,
      Q.card,subsetMask Q,t,baseL,baseR,maskBase,work,0,0] ++ [0,0])
    exact (frame_append_zeros _ 2).symm
  case round =>
    rintro j _ hj _ ⟨count,r,μ',rfl,hkeep⟩
    have hcap := ExplicitLayers.choose_le_offset (c := Q.card) hj
    have hEnumTime : LightQueryEnumeration.time V Q.card j ≤
        1400*(W+1)^2*(layerOffset Q.card t+1) := by
      have hv := Nat.pow_le_pow_left (Nat.succ_le_succ hV) 2
      have hb := (LightQueryEnumeration.time_bound hQcard).trans
        (Nat.mul_le_mul_left (1400*(V+1)^2) (Nat.succ_le_succ hcap))
      exact hb.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 1400 hv))
    have hSumTime : LightReportingSuffixSum.time W (Q.card.choose j) ≤
        8000*(W+1)^2*(layerOffset Q.card t+1) :=
      (LightReportingSuffixSum.time_bound W _).trans (Nat.mul_le_mul_left _ (Nat.succ_le_succ hcap))
    have hp : 1 ≤ (W+1)^2*(layerOffset Q.card t+1) := Nat.mul_pos (by positivity) (by omega)
    have hround : LightQueryEnumeration.time V Q.card j+
        LightReportingSuffixSum.time W (Q.card.choose j)+110 ≤ roundTime W Q.card t := by
      unfold roundTime
      nlinarith
    have he := LightQueryEnumeration.meets (d := d+1) (μ := μ')
      (t := j) (dst := maskBase) (work := work) C.enumerate C.weights C.leafProcs.setup.powers
      C.leafProcs.erase C.core Q hw henumSpace henumWord (by omega) (by omega) (by omega)
    unfold roundBody
    (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      first
        | refine Ends.callToThen (he _ (by omega)) ?_ ?_ ?_ ?_
        | refine Ends.callToThen he ?_ ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => omega
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
      on_goal -1 => (rintro newCount μ₁ ⟨hcount,hmaskSeg,_,hkeepEnum⟩; try with_unfolding_none refine Ends.skip ?_))
    have hkeep₁ : KeptBut μ μ₁ work maskBase (layerOffset Q.card t) := by
      intro i hi
      exact (hkeepEnum i ⟨hi.1,by rcases hi.2 with h | h <;> omega⟩).trans (hkeep i hi)
    have hstoredL₁ := LightSignedLeafBatch.storedThrough_of_on hstoredL (by
      intro i _ hi
      have ha := hi.trans_le hdataL
      exact hkeep₁ i ⟨by omega,Or.inl ha⟩)
    have hstoredR₁ := LightSignedLeafBatch.storedThrough_of_on hstoredR (by
      intro i _ hi
      have ha := hi.trans_le hdataR
      exact hkeep₁ i ⟨by omega,Or.inl ha⟩)
    have hsumWord : (((missingSets Q j).length*((2^stage*B)*(2^stage*D)) : ℕ) : ℤ) ≤ lim.word := by
      have hn := Nat.mul_le_mul_right ((2^stage*B)*(2^stage*D)) (hcap.trans (Nat.le_succ _))
      have hz : ((Q.card.choose j*((2^stage*B)*(2^stage*D)) : ℕ) : ℤ) ≤
          (((layerOffset Q.card t+1)*((2^stage*B)*(2^stage*D)) : ℕ) : ℤ) := by exact_mod_cast hn
      simpa only [missingSets_length] using hz.trans haccWord
    have hs := LightReportingSuffixSum.meets (d := d+1) (μ := μ₁) C.sum C.leafProcs
      hfit Q preL preR (missingSets Q j) f g hw hcut hstage (by omega) (by omega)
      (by simpa using (show maskBase+Q.card.choose j ≤ work by omega)) hspace hword hproductWord hsumWord
      hcardL hcardR hf hg (fun U hU => (missingSets_mem Q U j).mp hU) hstoredL₁ hstoredR₁ hmaskSeg (by omega)
    (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      first
        | refine Ends.callToThen (hs _ (by omega)) ?_ ?_ ?_ ?_
        | refine Ends.callToThen hs ?_ ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hcount, missingSets_length, ]; first | omega | (ring_nf; omega)) | omega | (simp [hcount, missingSets_length] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => omega
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, hcount, missingSets_length] <;> omega)
      on_goal -1 => (rintro res μ₂ ⟨hres,hkeepSum⟩; try with_unfolding_none refine Ends.skip ?_))
    have hnext := abs_le.mp (hacc (j+1) (by omega))
    have hres' : res = ((missingSets Q j).map fun U => leafWeight hfit f g stage preL preR (Q \ U)).sum := hres
    have hsucc := ExplicitLayers.valueSum_succ Q (leafWeight hfit f g stage preL preR) j
    (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.setToThen (ExplicitLayers.valueSum Q (leafWeight hfit f g stage preL preR) (j+1)) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hres', hsucc, ]; first | omega | (ring_nf; omega)) | omega | (simp [hres', hsucc] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, hres', hsucc] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
    refine ⟨by simp,newCount,res,μ₂,?_,?_⟩
    · simp [update_frame_setLocal]
    · intro i hi
      exact (hkeepSum i hi.1).trans (hkeep₁ i hi)
  case done =>
    intro σ _ h
    exact h
  case bound =>
    rintro j _ hj _ ⟨count,r,μ',rfl,_⟩
    ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
  case after =>
    rintro _ ⟨count,r,μ',rfl,hkeep⟩
    have ha := abs_le.mp (hacc t le_rfl)
    (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.setToThen (ExplicitLayers.valueSum Q (leafWeight hfit f g stage preL preR) t) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
    exact ⟨by simp,hkeep⟩

theorem time_bound {W c t : ℕ} (ht : t ≤ W+1) :
    time W c t ≤ 11000*(W+1)^3*(layerOffset c t+1) := by
  have hp : 1 ≤ (W+1)^2*(layerOffset c t+1) := Nat.mul_pos (by positivity) (by omega)
  have hm := Nat.mul_le_mul_right (roundTime W c t+30) ht
  unfold time roundTime at *
  nlinarith

end ThreeSum.LightReportingSuffixExplicit
end

section
/-! unit: Submission.ThreeSum.LightReportingSuffixQuery (from Submission/Submission/ThreeSum/LightReportingSuffixQuery.lean) -/

/-!
# The complete sparse query consumes suffix-local box tables

Explicit leaves use local output-sensitive enumeration and global source
reads; canonical boxes use only local-width compact addresses. The exact
finite partition yields the same global source Möbius value.
-/

namespace ThreeSum.LightReportingSuffixQuery

open Light ThreeSum.SubsetAddress ThreeSum.LightPascal ThreeSum.LightSubsetAddress
open ReportingHostSuffix
open scoped BigOperators

variable {lim : Limits}

def body (pExplicit pBoxes pSign : ℕ) : Stmt :=
  (Stmt.seq (
  .call pExplicit [v 0,v 1,v 2,v 3,v 4,v 5,v 6,v 7,v 8,v 9,v 10,v 11,v 12,v 13,v 16,v 17] 18 ) (Stmt.seq (
  .call pBoxes [v 7,v 14,v 9,v 10,v 11,v 15,v 16,v 17] 19 ) (Stmt.seq (
  .set 20 ((Expr.op Op.add (v 18 ) ( v 19))) ) (
  .call pSign [v 20,v 9] 0
))))

def program : Program := LightSparseQuery.program ++
  [LightMaskUnion.body 17 20,LightSignedLeafGeneral.body 24 10 22,
    LightReportingSuffixSum.body 25,LightReportingSuffixExplicit.body 3 26,body 27 2 22]

def leafProcs : LightSignedLeafCell.Procs program 25 13 where
  pUnion := 24
  pLookup := 10
  pSign := 22
  pSize := 12
  pSetup := 14
  pBuild := 15
  pFill := 16
  pRow := 21
  pLinear := 23
  pPowers := 17
  pRank := 18
  pOffset := 19
  pErase := 20
  leaf := rfl
  union := rfl
  lookup := rfl
  sign := rfl
  size := rfl
  address := rfl
  setup := ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  offset := rfl
  erase := rfl

def explicitProcs : LightReportingSuffixExplicit.Procs program 3 26 :=
  ⟨4,5,25,13,leafProcs,rfl,rfl,rfl,rfl⟩

def boxProcs : LightCanonicalBoxSum.Procs program 3 7 where
  pWeights := 4
  pPowers := 17
  pErase := 20
  pCore := 5
  pBox := 9
  pMinimum := 11
  pLookup := 10
  pSize := 12
  pAddress := 13
  pSetup := 14
  pBuild := 15
  pFill := 16
  pRow := 21
  pLinear := 23
  pRank := 18
  pOffset := 19
  enumerate := rfl
  weights := rfl
  erase := rfl
  core := rfl
  sum := rfl
  box := rfl
  minimum := rfl
  lookup := rfl
  size := rfl
  address := rfl
  table := ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  offset := rfl

def time (W V c t : ℕ) : ℕ :=
  LightReportingSuffixExplicit.time W c t+LightCanonicalBoxSum.time V c t+LightSign.time V+90

theorem program_meets
    {μ : ℕ → ℤ} {W V offset cut stage t baseL baseR boxCut boxBase maskBase work B D d : ℕ}
    (hfit : offset+V ≤ W) (Q : Finset (Fin V)) (preL preR : Finset (Fin W))
    (f g : Finset (Fin W) → ℤ)
    (hw : (lim.space : ℤ) ≤ lim.word) (hcut : cut ≤ W) (hstage : stage ≤ W)
    (hdataL : baseL+(W+1)*downsetCap W cut ≤ maskBase)
    (hdataR : baseR+(W+1)*downsetCap W cut ≤ maskBase)
    (hdataBox : boxBase+(V+1)*downsetCap V boxCut ≤ maskBase)
    (hmasks : maskBase+LightSparseQuery.queryItems Q.card t ≤ work)
    (hspace : work+1+tableSize W+(W+1) ≤ lim.space)
    (hword : (((W+1)*2^(W+1) : ℕ) : ℤ) ≤ lim.word)
    (hvalueWord : (LightSparseQuery.magnitudeBound V stage Q.card t B D : ℤ) ≤ lim.word)
    (ht : t ≤ Q.card+1) (hboxCut : boxCut ≤ Q.card) (hflags : Q.card-t ≤ boxCut)
    (hdisjL : Disjoint preL (liftSet hfit Q)) (hdisjR : Disjoint preR (liftSet hfit Q))
    (hcardL : (preL ∪ liftSet hfit Q).card ≤ cut)
    (hcardR : (preR ∪ liftSet hfit Q).card ≤ cut)
    (hf : ∀ T, T.card ≤ cut → |f T| ≤ B)
    (hg : ∀ T, T.card ≤ cut → |g T| ≤ D)
    (hstoredL : LightZetaStages.StoredThrough μ baseL cut f W)
    (hstoredR : LightZetaStages.StoredThrough μ baseR cut g W)
    (hstoredBox : LightBoxStages.StoredThrough μ boxBase boxCut
      (leafWeight hfit f g stage preL preR) V)
    (hd : d+W+9 ≤ lim.depth) :
    Meets lim program 28 d
      [W,cut,stage,preL.card,subsetMask preL,preR.card,subsetMask preR,V,2^offset,
        Q.card,subsetMask Q,t,baseL,baseR,boxCut,boxBase,maskBase,work] μ (time W V Q.card t)
      (fun r μ' =>
        r = Subset.mobius (fun S => SubsetStages.stageValue f stage (preL ∪ S)*
          SubsetStages.stageValue g stage (preR ∪ S)) (liftSet hfit Q) ∧
        KeptBut μ μ' work maskBase (LightSparseQuery.queryItems Q.card t)) := by
  have hV : V ≤ W := by omega
  have hQcard : Q.card ≤ V := by simpa using Finset.card_le_univ Q
  have hboxV : boxCut ≤ V := hboxCut.trans hQcard
  have hoff : layerOffset Q.card t ≤ LightSparseQuery.queryItems Q.card t := by
    unfold LightSparseQuery.queryItems; omega
  have hchoose : Q.card.choose t ≤ LightSparseQuery.queryItems Q.card t := by
    unfold LightSparseQuery.queryItems; omega
  have hproduct : (2^stage*B)*(2^stage*D) ≤ 2^V*((2^stage*B)*(2^stage*D)) :=
    Nat.le_mul_of_pos_left _ (Nat.two_pow_pos V)
  have hfullBound : 2^V*((2^stage*B)*(2^stage*D)) ≤ LightSparseQuery.magnitudeBound V stage Q.card t B D :=
    Nat.le_mul_of_pos_left _ (by unfold LightSparseQuery.queryItems; omega)
  have heBound : (layerOffset Q.card t+1)*((2^stage*B)*(2^stage*D)) ≤
      LightSparseQuery.magnitudeBound V stage Q.card t B D :=
    Nat.mul_le_mul (Nat.succ_le_succ hoff) hproduct
  have hbBound : Q.card.choose t*(2^V*((2^stage*B)*(2^stage*D))) ≤
      LightSparseQuery.magnitudeBound V stage Q.card t B D :=
    Nat.mul_le_mul_right _ (hchoose.trans (Nat.le_succ _))
  have hExplicitWord : (((layerOffset Q.card t+1)*((2^stage*B)*(2^stage*D)) : ℕ) : ℤ) ≤ lim.word :=
    (by exact_mod_cast heBound : (((layerOffset Q.card t+1)*((2^stage*B)*(2^stage*D)) : ℕ) : ℤ) ≤
      (LightSparseQuery.magnitudeBound V stage Q.card t B D : ℤ)).trans hvalueWord
  have hBoxWord : ((Q.card.choose t*(2^V*((2^stage*B)*(2^stage*D))) : ℕ) : ℤ) ≤ lim.word :=
    (by exact_mod_cast hbBound : ((Q.card.choose t*(2^V*((2^stage*B)*(2^stage*D))) : ℕ) : ℤ) ≤
      (LightSparseQuery.magnitudeBound V stage Q.card t B D : ℤ)).trans hvalueWord
  have hCL : preL.card+Q.card ≤ cut := by
    simpa only [Finset.card_union_of_disjoint hdisjL,liftSet_card] using hcardL
  have hCR : preR.card+Q.card ≤ cut := by
    simpa only [Finset.card_union_of_disjoint hdisjR,liftSet_card] using hcardR
  have hweight (S : Finset (Fin V)) (hS : S.card ≤ Q.card) :
      |leafWeight hfit f g stage preL preR S| ≤ (((2^stage*B)*(2^stage*D) : ℕ) : ℤ) := by
    apply leafWeight_abs_le (sourceCut := cut) hfit f g preL preR S hstage
    · have he := Finset.card_union_le preL (liftSet hfit S)
      rw [liftSet_card] at he
      exact he.trans (by omega)
    · have he := Finset.card_union_le preR (liftSet hfit S)
      rw [liftSet_card] at he
      exact he.trans (by omega)
    · exact hf
    · exact hg
  have htotal : |∑ S ∈ Q.powerset, leafWeight hfit f g stage preL preR S| ≤ lim.word := by
    have hs : |∑ S ∈ Q.powerset, leafWeight hfit f g stage preL preR S| ≤
        ((2^Q.card*((2^stage*B)*(2^stage*D)) : ℕ) : ℤ) := by
      calc
        _ ≤ ∑ S ∈ Q.powerset, |leafWeight hfit f g stage preL preR S| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _S ∈ Q.powerset, (((2^stage*B)*(2^stage*D) : ℕ) : ℤ) :=
          Finset.sum_le_sum fun S hS => hweight S (Finset.card_le_card (Finset.mem_powerset.mp hS))
        _ = _ := by simp [Nat.cast_mul]
    have hn : 2^Q.card*((2^stage*B)*(2^stage*D)) ≤ LightSparseQuery.magnitudeBound V stage Q.card t B D :=
      (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) hQcard)).trans hfullBound
    have hz : ((2^Q.card*((2^stage*B)*(2^stage*D)) : ℕ) : ℤ) ≤
        (LightSparseQuery.magnitudeBound V stage Q.card t B D : ℤ) := by exact_mod_cast hn
    exact hs.trans (hz.trans hvalueWord)
  apply Meets.of_body (p := 28) (by rfl : program[28]? = some (body 27 2 22))
  unfold body time
  have he := LightReportingSuffixExplicit.meets (P := program) (pMain := 27) (d := d+1) (μ := μ) (t := t)
    (baseL := baseL) (baseR := baseR) (maskBase := maskBase) (work := work)
    rfl explicitProcs hfit Q preL preR f g hw hcut hstage hdataL hdataR (by omega) hspace hword
    hExplicitWord ht hcardL hcardR hf hg hstoredL hstoredR (by omega)
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      first
        | refine Ends.callToThen (he _ (by omega)) ?_ ?_ ?_ ?_
        | refine Ends.callToThen he ?_ ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => omega
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
      on_goal -1 => (rintro explicit μ₁ ⟨heValue,hkeepE⟩; try with_unfolding_none refine Ends.skip ?_))
  have hstoredBox₁ := ReportingHostQueryBounds.boxStored_of_on hstoredBox (by
    intro i _ hi
    have ha := hi.trans_le hdataBox
    exact hkeepE i ⟨by omega,Or.inl ha⟩)
  have hb := LightCanonicalBoxSum.meets (P := program) (pMain := 2) (d := d+1) (μ := μ₁) (t := t)
    (base := boxBase) (maskBase := maskBase) (work := work)
    rfl boxProcs Q (leafWeight hfit f g stage preL preR) hw hboxV hdataBox (by omega)
    (LightReportingSuffixCell.small_space hV hspace) (LightReportingSuffixCell.small_word hV hword)
    hBoxWord ht hflags (fun S hS => hweight S (hS.trans hboxCut)) hstoredBox₁ (by omega)
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      first
        | refine Ends.callToThen (hb _ (by omega)) ?_ ?_ ?_ ?_
        | refine Ends.callToThen hb ?_ ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => omega
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
      on_goal -1 => (rintro boxes μ₂ ⟨hbValue,hkeepB⟩; try with_unfolding_none refine Ends.skip ?_))
  have hsum : explicit+boxes = ∑ S ∈ Q.powerset, leafWeight hfit f g stage preL preR S := by
    rw [heValue,hbValue]
    exact (ExplicitLayers.sparse_identity Q (leafWeight hfit f g stage preL preR) t).symm
  have htotalSides := abs_le.mp htotal
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.setToThen (∑ S ∈ Q.powerset, leafWeight hfit f g stage preL preR S) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hsum, ]; first | omega | (ring_nf; omega)) | omega | (simp [hsum] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, hsum] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
  have hs := LightSign.meets (P := program) (pMain := 22) (d := d+1) (μ := μ₂)
    (e := Q.card) rfl hw (by omega) htotal
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      first
        | refine Ends.callToThen (hs _ (by omega)) ?_ ?_ ?_ ?_
        | refine Ends.callToThen hs ?_ ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, LightSign.time, ]; first | omega | (ring_nf; omega)) | omega | (simp [LightSign.time] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => omega
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, LightSign.time] <;> omega)
      on_goal -1 => (rintro res μ₃ ⟨hres,hmem⟩; try with_unfolding_none refine Ends.skip ?_))
  subst μ₃
  refine ⟨hres.trans (query_eq_local_signed_sum hfit f g stage preL preR Q).symm,?_⟩
  intro i hi
  exact (hkeepB i ⟨hi.1,by rcases hi.2 with h | h <;> omega⟩).trans
    (hkeepE i ⟨hi.1,by rcases hi.2 with h | h <;> omega⟩)

theorem time_bound {W V c t : ℕ} (hV : V ≤ W) (hc : c ≤ V) (ht : t ≤ c+1) :
    time W V c t ≤ 17000*(W+1)^3*(LightSparseQuery.queryItems c t+1) := by
  have he := LightReportingSuffixExplicit.time_bound (c := c) (by omega : t ≤ W+1)
  have hb := LightCanonicalBoxSum.time_bound (t := t) hc
  have h₂₃ : (V+1)^2 ≤ (W+1)^3 :=
    (Nat.pow_le_pow_left (Nat.succ_le_succ hV) 2).trans
      (Nat.pow_le_pow_right (by omega) (by omega))
  have ho : layerOffset c t+1 ≤ LightSparseQuery.queryItems c t+1 := by unfold LightSparseQuery.queryItems; omega
  have hh : c.choose t+1 ≤ LightSparseQuery.queryItems c t+1 := by unfold LightSparseQuery.queryItems; omega
  have he' := Nat.mul_le_mul_left (11000*(W+1)^3) ho
  have hb' := Nat.mul_le_mul (Nat.mul_le_mul_left 5200 h₂₃) hh
  have hpos : 1 ≤ (W+1)^3*(LightSparseQuery.queryItems c t+1) := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have hlin : V+1 ≤ (W+1)^3 := (Nat.succ_le_succ hV).trans
    (by simpa using (Nat.pow_le_pow_right (by omega : 1 ≤ W+1) (by decide : 1 ≤ 3)))
  have hm := Nat.le_mul_of_pos_right ((W+1)^3) (by omega : 0 < LightSparseQuery.queryItems c t+1)
  unfold time LightSign.time
  nlinarith

end ThreeSum.LightReportingSuffixQuery
end

section
/-! unit: Submission.ThreeSum.LightReportingSuffixLower (from Submission/Submission/ThreeSum/LightReportingSuffixLower.lean) -/

/-!
# Actual global-to-local suffix-mask conversion

The program constructs powers once, tests each suffix coordinate using the
verified mask-bit procedure, and accumulates its local power. Runtime is
quadratic in the width, independent of the numeric mask value.
-/

namespace ThreeSum.LightReportingSuffixLower

open Light Finset ThreeSum.SubsetAddress ThreeSum.LightSubsetAddress
open ReportingHostSuffix MaskErase

variable {lim : Limits} {P : Program}

def scanMask {V : ℕ} (S : Finset (Fin V)) (j : ℕ) : ℕ :=
  subsetMask (S.filter fun i => i.val < j)

@[simp] theorem scanMask_zero {V : ℕ} (S : Finset (Fin V)) : scanMask S 0 = 0 := by
  simp [scanMask]

@[simp] theorem scanMask_all {V : ℕ} (S : Finset (Fin V)) : scanMask S V = subsetMask S := by
  have he : S.filter (fun i => i.val < V) = S := Finset.filter_true_of_mem (fun i _ => i.isLt)
  rw [scanMask,he]

theorem scanMask_succ {V j : ℕ} (S : Finset (Fin V)) (hj : j < V) :
    scanMask S (j+1) = scanMask S j+if (⟨j,hj⟩ : Fin V) ∈ S then 2^j else 0 := by
  let i : Fin V := ⟨j,hj⟩
  have hf : S.filter (fun x => x.val < j+1) =
      if i ∈ S then insert i (S.filter fun x => x.val < j) else S.filter fun x => x.val < j := by
    ext x
    by_cases he : x = i
    · subst x
      by_cases hs : i ∈ S <;> simp [hs,i]
    · have hx : x.val ≠ j := by intro hv; apply he; exact Fin.ext hv
      by_cases hs : i ∈ S <;> simp only [hs,ite_true,ite_false,Finset.mem_filter,Finset.mem_insert,he,false_or]
      <;> constructor <;> rintro ⟨hxs,hxj⟩ <;> exact ⟨hxs,by omega⟩
  unfold scanMask
  rw [hf]
  by_cases hs : i ∈ S
  · rw [if_pos hs]
    rw [MaskDifference.subsetMask_sum,Finset.sum_insert (by simp [i])]
    rw [MaskDifference.subsetMask_sum]
    simp only [i,hs,ite_true]
    omega
  · simp only [hs,ite_false,i,Nat.add_zero]

def roundBody (pErase : ℕ) : Stmt :=
  (Stmt.seq (
  .call pErase [v 0,(Expr.op Op.add (v 2 ) ( v 7)),v 3,v 0,v 4] 8 ) (
  .ite ((Cond.eq (v 8 ) ( v 3))) .skip (.set 6 ((Expr.op Op.add (v 6 ) ( M ((Expr.op Op.add (v 4 ) ( v 7)))))))
))

def body (pPowers pErase : ℕ) : Stmt :=
  (Stmt.seq (
  .call pPowers [v 4,(Expr.op Op.add (v 0 ) ( k 1)),k 2] 5 ) (Stmt.seq (
  .set 6 (k 0) ) (Stmt.seq (
  .for 7 (v 1) (roundBody pErase) ) (
  .set 0 (v 6)
))))

def time (W V : ℕ) : ℕ := powTableTime (W+1)+V*(LightMaskErase.time W+100)+100

def Inv {W V offset : ℕ} (hfit : offset+V ≤ W) (S : Finset (Fin V))
    (μ : ℕ → ℤ) (powers : ℕ) (ret : ℤ) (j : ℕ) (σ : State) : Prop :=
  ∃ r : ℤ, σ = ⟨frame [W,V,offset,subsetMask (liftSet hfit S),powers,ret,scanMask S j,j,r],μ⟩

theorem meets {pMain pPowers pErase : ℕ}
    (hmain : P[pMain]? = some (body pPowers pErase))
    (hpowers : P[pPowers]? = some powTableBody)
    (herase : P[pErase]? = some (LightMaskErase.body pErase))
    {μ : ℕ → ℤ} {W V offset powers d : ℕ} (hfit : offset+V ≤ W) (S : Finset (Fin V))
    (hw : (lim.space : ℤ) ≤ lim.word)
    (hspace : powers+(W+1) ≤ lim.space)
    (hword : ((2^(W+1) : ℕ) : ℤ) ≤ lim.word)
    (hd : d+W+1 ≤ lim.depth) :
    Meets lim P pMain d [W,V,offset,subsetMask (liftSet hfit S),powers] μ (time W V)
      (fun r μ' => r = (subsetMask S : ℤ) ∧ Powers μ' powers W ∧ Kept μ μ' powers) := by
  have hV : V ≤ W := by omega
  have htwo : (2 : ℤ) ≤ lim.word := by
    have hp : (2^1 : ℕ) ≤ 2^(W+1) := Nat.pow_le_pow_right (by decide) (by omega)
    exact (by exact_mod_cast hp : (2 : ℤ) ≤ ((2^(W+1) : ℕ) : ℤ)).trans hword
  have hpartWord (j : ℕ) : (scanMask S j : ℤ) ≤ lim.word := by
    have hp : scanMask S j ≤ 2^(W+1) :=
      (Nat.le_of_lt (subsetMask_isMask (S.filter fun i => i.val < j)).1).trans
        (Nat.pow_le_pow_right (by decide) (by omega))
    exact (by exact_mod_cast hp : (scanMask S j : ℤ) ≤ ((2^(W+1) : ℕ) : ℤ)).trans hword
  apply Meets.of_body hmain
  unfold body time
  have hp := powTable_meets (P := P) (d := d+1) (μ := μ) (dst := powers) (L := W+1) (b := 2)
    hpowers hw hspace (by
      intro j hj
      exact (Int.ofNat_le.mpr (Nat.pow_le_pow_right (by decide) hj)).trans hword)
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      first
        | refine Ends.callToThen (hp _ (by omega)) ?_ ?_ ?_ ?_
        | refine Ends.callToThen hp ?_ ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, powTableTime, LightMaskErase.time, ]; first | omega | (ring_nf; omega)) | omega | (simp [powTableTime, LightMaskErase.time] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => omega
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, powTableTime, LightMaskErase.time] <;> omega)
      on_goal -1 => (rintro ret μ₁ ⟨hpows,hkeepPowers⟩; try with_unfolding_none refine Ends.skip ?_))
  have hPowers : Powers μ₁ powers W := powers_of_segment hpows
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.setToThen (0 : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, LightMaskErase.time, ]; first | omega | (ring_nf; omega)) | omega | (simp [LightMaskErase.time] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, LightMaskErase.time] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
  refine Ends.pieceThen (Ends.for
    (T := V*(LightMaskErase.time W+90)+20)
    (Q := Inv hfit S μ₁ powers ret V) (Inv hfit S μ₁ powers ret)
    V (LightMaskErase.time W+80) ?start ?round ?done ?bound (hT := by (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega))))) ?after
  case start =>
    refine ⟨0,?_⟩
    simp [update_frame_setLocal]
    change frame [(W : ℤ),V,offset,subsetMask (liftSet hfit S),powers,ret,0,0] =
      frame ([(W : ℤ),V,offset,subsetMask (liftSet hfit S),powers,ret,0,0] ++ [0])
    exact (frame_append_zeros _ 1).symm
  case round =>
    rintro j _ hj _ ⟨r,rfl⟩
    have he := LightMaskErase.meets herase μ₁ hw hspace hword hPowers
      W (offset+j) (subsetMask (liftSet hfit S)) le_rfl (by omega)
      (subsetMask_isMask _).1 (d+1) (by omega)
    have hbit : eraseMask W (offset+j) (subsetMask (liftSet hfit S)) ≠ subsetMask (liftSet hfit S) ↔
        (⟨j,hj⟩ : Fin V) ∈ S := by
      simpa [liftSet] using eraseMask_ne_iff (liftSet hfit S) (shiftEmbedding offset hfit ⟨j,hj⟩)
    unfold roundBody
    (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      first
        | refine Ends.callToThen (he _ (by omega)) ?_ ?_ ?_ ?_
        | refine Ends.callToThen he ?_ ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, LightMaskErase.time, ]; first | omega | (ring_nf; omega)) | omega | (simp [LightMaskErase.time] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => omega
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, LightMaskErase.time] <;> omega)
      on_goal -1 => (rintro found μ₂ ⟨hfound,hmem⟩; try with_unfolding_none refine Ends.skip ?_))
    subst μ₂
    (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.iteIffThen (found = (subsetMask (liftSet hfit S) : ℤ)) (fun heq => ?_) (fun hne => ?_) ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, LightMaskErase.time, ]; first | omega | (ring_nf; omega)) | omega | (simp [LightMaskErase.time] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, LightMaskErase.time] <;> omega)
      all_goals repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
    · have hs : (⟨j,hj⟩ : Fin V) ∉ S := by
        intro hs
        exact (hbit.mpr hs) (by exact_mod_cast hfound.symm.trans heq)
      with_unfolding_none refine Ends.skip ?_
      refine ⟨by simp,found,?_⟩
      simp [update_frame_setLocal,scanMask_succ S hj,hs]
    · have hs : (⟨j,hj⟩ : Fin V) ∈ S := by
        apply hbit.mp
        intro heq
        apply hne
        rw [hfound,heq]
      have hpj := hPowers j (by omega)
      have hsum : (scanMask S j : ℤ)+μ₁ (powers+j) = (scanMask S (j+1) : ℤ) := by
        rw [hpj,scanMask_succ S hj,if_pos hs]
        push_cast
        rfl
      have hbound := hpartWord (j+1)
      (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.setToThen (scanMask S (j+1) : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hsum, LightMaskErase.time, ]; first | omega | (ring_nf; omega)) | omega | (simp [hsum, LightMaskErase.time] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, hsum, LightMaskErase.time] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
      refine ⟨by simp,found,?_⟩
      simp [update_frame_setLocal]
  case done =>
    intro σ _ h
    exact h
  case bound =>
    rintro j _ hj _ ⟨r,rfl⟩
    ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
  case after =>
    rintro _ ⟨r,rfl⟩
    have hbound := hpartWord V
    (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.setToThen (subsetMask S : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, scanMask_all, ]; first | omega | (ring_nf; omega)) | omega | (simp [scanMask_all] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, scanMask_all] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
    refine ⟨by simp,hPowers,?_⟩
    intro i hi
    exact hkeepPowers i (Or.inl hi)

def program : Program := [body 1 2,powTableBody,LightMaskErase.body 2]

theorem time_bound {W V : ℕ} (hV : V ≤ W) : time W V ≤ 400*(W+1)^2 := by
  have hm := Nat.mul_le_mul_right (LightMaskErase.time W+100) hV
  unfold time powTableTime LightMaskErase.time at *
  nlinarith

end ThreeSum.LightReportingSuffixLower
end

section
/-! unit: Submission.ThreeSum.LightReportingSuffixQueryHost (from Submission/Submission/ThreeSum/LightReportingSuffixQueryHost.lean) -/

/-!
# Complete suffix-local querying from the physical global query mask

The host computes the local query mask by a bounded bit scan, reads the
lifting factor from its own power table, and executes the complete local-box
sparse query. No local-mask conversion or power table is supplied by a caller.
-/

namespace ThreeSum.LightReportingSuffixQueryHost

open Light ThreeSum.SubsetAddress ThreeSum.LightPascal ThreeSum.LightSubsetAddress
open ReportingHostSuffix

variable {lim : Limits}

def body (pLower pQuery : ℕ) : Stmt :=
  (Stmt.seq (
  .call pLower [v 0,v 7,v 8,v 10,v 17] 18 ) (Stmt.seq (
  .set 19 (M ((Expr.op Op.add (v 17 ) ( v 8)))) ) (
  .call pQuery [v 0,v 1,v 2,v 3,v 4,v 5,v 6,v 7,v 19,v 9,v 18,v 11,v 12,v 13,v 14,v 15,v 16,v 17] 0
)))

def suffix : Program := [LightReportingSuffixLower.body 17 20,body 29 28]
def program : Program := LightReportingSuffixQuery.program ++ suffix
def time (W V c t : ℕ) : ℕ := LightReportingSuffixLower.time W V+LightReportingSuffixQuery.time W V c t+100

theorem program_meets
    {μ : ℕ → ℤ} {W V offset cut stage t baseL baseR boxCut boxBase maskBase work B D d : ℕ}
    (hfit : offset+V ≤ W) (Q : Finset (Fin V)) (preL preR : Finset (Fin W))
    (f g : Finset (Fin W) → ℤ)
    (hw : (lim.space : ℤ) ≤ lim.word) (hcut : cut ≤ W) (hstage : stage ≤ W)
    (hdataL : baseL+(W+1)*downsetCap W cut ≤ maskBase)
    (hdataR : baseR+(W+1)*downsetCap W cut ≤ maskBase)
    (hdataBox : boxBase+(V+1)*downsetCap V boxCut ≤ maskBase)
    (hmasks : maskBase+LightSparseQuery.queryItems Q.card t ≤ work)
    (hspace : work+1+tableSize W+(W+1) ≤ lim.space)
    (hword : (((W+1)*2^(W+1) : ℕ) : ℤ) ≤ lim.word)
    (hvalueWord : (LightSparseQuery.magnitudeBound V stage Q.card t B D : ℤ) ≤ lim.word)
    (ht : t ≤ Q.card+1) (hboxCut : boxCut ≤ Q.card) (hflags : Q.card-t ≤ boxCut)
    (hdisjL : Disjoint preL (liftSet hfit Q)) (hdisjR : Disjoint preR (liftSet hfit Q))
    (hcardL : (preL ∪ liftSet hfit Q).card ≤ cut)
    (hcardR : (preR ∪ liftSet hfit Q).card ≤ cut)
    (hf : ∀ T, T.card ≤ cut → |f T| ≤ B)
    (hg : ∀ T, T.card ≤ cut → |g T| ≤ D)
    (hstoredL : LightZetaStages.StoredThrough μ baseL cut f W)
    (hstoredR : LightZetaStages.StoredThrough μ baseR cut g W)
    (hstoredBox : LightBoxStages.StoredThrough μ boxBase boxCut (leafWeight hfit f g stage preL preR) V)
    (hd : d+W+10 ≤ lim.depth) :
    Meets lim program 30 d
      [W,cut,stage,preL.card,subsetMask preL,preR.card,subsetMask preR,V,offset,
        Q.card,subsetMask (liftSet hfit Q),t,baseL,baseR,boxCut,boxBase,maskBase,work]
      μ (time W V Q.card t)
      (fun r μ' =>
        r = Subset.mobius (fun S => SubsetStages.stageValue f stage (preL ∪ S)*
          SubsetStages.stageValue g stage (preR ∪ S)) (liftSet hfit Q) ∧
        KeptBut μ μ' work maskBase (LightSparseQuery.queryItems Q.card t)) := by
  have hpowWord : ((2^(W+1) : ℕ) : ℤ) ≤ lim.word := by
    have hn : 2^(W+1) ≤ (W+1)*2^(W+1) := Nat.le_mul_of_pos_left _ (by omega)
    exact (by exact_mod_cast hn : ((2^(W+1) : ℕ) : ℤ) ≤
      (((W+1)*2^(W+1) : ℕ) : ℤ)).trans hword
  have hfactorWord : ((2^offset : ℕ) : ℤ) ≤ lim.word :=
    (Int.ofNat_le.mpr (Nat.pow_le_pow_right (by decide) (by omega))).trans hpowWord
  apply Meets.of_body (p := 30) (by rfl : program[30]? = some (body 29 28))
  unfold body time
  have hl := LightReportingSuffixLower.meets (P := program) (pMain := 29) (pPowers := 17) (pErase := 20)
    (d := d+1) (μ := μ) (powers := work) rfl rfl rfl hfit Q hw (by omega) hpowWord (by omega)
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      first
        | refine Ends.callToThen (hl _ (by omega)) ?_ ?_ ?_ ?_
        | refine Ends.callToThen hl ?_ ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, LightReportingSuffixLower.time, LightReportingSuffixQuery.time, ]; first | omega | (ring_nf; omega)) | omega | (simp [LightReportingSuffixLower.time, LightReportingSuffixQuery.time] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => omega
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, LightReportingSuffixLower.time, LightReportingSuffixQuery.time] <;> omega)
      on_goal -1 => (rintro localMask μ₁ ⟨hlocal,hpowers,hkeepLower⟩; try with_unfolding_none refine Ends.skip ?_))
  have hread : μ₁ (work+offset) = ((2^offset : ℕ) : ℤ) := hpowers offset (by omega)
  have hreadInt : μ₁ (work+offset) = (2 : ℤ)^offset := by simpa using hread
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.setToThen (2^offset : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hread, hreadInt, LightReportingSuffixLower.time, LightReportingSuffixQuery.time, ]; first | omega | (ring_nf; omega)) | omega | (simp [hread, hreadInt, LightReportingSuffixLower.time, LightReportingSuffixQuery.time] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, hread, hreadInt, LightReportingSuffixLower.time, LightReportingSuffixQuery.time] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
  have hstoredL₁ := LightSignedLeafBatch.storedThrough_of_on hstoredL (by
    intro i _ hi
    exact hkeepLower i ((hi.trans_le hdataL).trans_le (by omega)))
  have hstoredR₁ := LightSignedLeafBatch.storedThrough_of_on hstoredR (by
    intro i _ hi
    exact hkeepLower i ((hi.trans_le hdataR).trans_le (by omega)))
  have hstoredBox₁ := ReportingHostQueryBounds.boxStored_of_on hstoredBox (by
    intro i _ hi
    exact hkeepLower i ((hi.trans_le hdataBox).trans_le (by omega)))
  have hq := (LightReportingSuffixQuery.program_meets (d := d+1) (μ := μ₁)
    hfit Q preL preR f g hw hcut hstage hdataL hdataR hdataBox hmasks hspace hword hvalueWord
    ht hboxCut hflags hdisjL hdisjR hcardL hcardR hf hg hstoredL₁ hstoredR₁ hstoredBox₁ (by omega)).append suffix
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      first
        | refine Ends.callToThen (hq _ (by omega)) ?_ ?_ ?_ ?_
        | refine Ends.callToThen hq ?_ ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hlocal, LightReportingSuffixLower.time, LightReportingSuffixQuery.time, ]; first | omega | (ring_nf; omega)) | omega | (simp [hlocal, LightReportingSuffixLower.time, LightReportingSuffixQuery.time] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => omega
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, hlocal, LightReportingSuffixLower.time, LightReportingSuffixQuery.time] <;> omega)
      on_goal -1 => (rintro res μ₂ ⟨hres,hkeepQuery⟩; try with_unfolding_none refine Ends.skip ?_))
  refine ⟨hres,?_⟩
  intro i hi
  exact (hkeepQuery i hi).trans (hkeepLower i hi.1)

theorem time_bound {W V c t : ℕ} (hV : V ≤ W) (hc : c ≤ V) (ht : t ≤ c+1) :
    time W V c t ≤ 18000*(W+1)^3*(LightSparseQuery.queryItems c t+1) := by
  have hl := LightReportingSuffixLower.time_bound hV
  have hq := LightReportingSuffixQuery.time_bound hV hc ht
  have hp : (W+1)^2 ≤ (W+1)^3 := Nat.pow_le_pow_right (by omega) (by omega)
  have hm : (W+1)^3 ≤ (W+1)^3*(LightSparseQuery.queryItems c t+1) :=
    Nat.le_mul_of_pos_right _ (by omega)
  have hpos : 1 ≤ (W+1)^3*(LightSparseQuery.queryItems c t+1) := Nat.one_le_iff_ne_zero.mpr (by positivity)
  unfold time
  nlinarith

end ThreeSum.LightReportingSuffixQueryHost
end

section
/-! unit: Submission.ThreeSum.LightReportingSuffixQueryIndexed (from Submission/Submission/ThreeSum/LightReportingSuffixQueryIndexed.lean) -/

/-! # The actual physical-global-mask/local-box query returns the original raw prefix count -/

namespace ThreeSum.LightReportingSuffixQueryIndexed

open Light Finset ThreeSum.SubsetAddress ThreeSum.LightPascal
open BlockRows BlockForced BlockEncoding BlockIndexedQuery StoredReporting
open GlobalEncoding LocalCoverBounds RawIncidences RawReporting RawPrefixCounts LightBlockQuery
open ReportingHostSuffix

variable {lim : Limits}
variable {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
  [DecidableEq α] [DecidableEq β] [DecidableEq γ]

theorem program_meets
    {μ : ℕ → ℤ} {h J k t baseL baseR boxCut boxBase maskBase work depth : ℕ}
    (pMod shift : ℤ) (A : Finset α) (B : Finset β) (C : Finset γ)
    (a : α → ℤ) (b : β → ℤ) (c : γ → ℤ) (w : Wanted h J α)
    (pre : List (Finset (Fin (512*h)))) (hk : k ≤ J) (hp : ValidPrefix w.2.2 k pre)
    (hkey : w.1 ∈ A ∧ globalModulus h J ∣
      (a w.1 % pMod+lift w.2.1*pMod+shift)-globalKey w.2.2)
    (hw : (lim.space : ℤ) ≤ lim.word)
    (hdataL : baseL+(width h J+1)*downsetCap (width h J) (sourceCut h J) ≤ maskBase)
    (hdataR : baseR+(width h J+1)*downsetCap (width h J) (sourceCut h J) ≤ maskBase)
    (hdataBox : boxBase+(suffixStage J (512*h) k+1)*downsetCap (suffixStage J (512*h) k) boxCut ≤ maskBase)
    (hmasks : maskBase+LightSparseQuery.queryItems (residualSize h J k) t ≤ work)
    (hspace : work+1+tableSize (width h J)+(width h J+1) ≤ lim.space)
    (hword : (((width h J+1)*2^(width h J+1) : ℕ) : ℤ) ≤ lim.word)
    (hvalueWord : (LightSparseQuery.magnitudeBound (suffixStage J (512*h) k) (suffixStage J (512*h) k)
      (residualSize h J k) t B.card C.card : ℤ) ≤ lim.word)
    (ht : t ≤ residualSize h J k+1) (hboxCut : boxCut ≤ residualSize h J k)
    (hflags : residualSize h J k-t ≤ boxCut)
    (hstoredL : LightZetaStages.StoredThrough μ baseL (sourceCut h J)
      (leftSource pMod B b w.2.2) (width h J))
    (hstoredR : LightZetaStages.StoredThrough μ baseR (sourceCut h J)
      (rightSource pMod shift C c w.2.2) (width h J))
    (hstoredBox : LightBoxStages.StoredThrough μ boxBase boxCut
      (LightReportingSuffixBoxes.localLeaf hk pMod shift B C b c w.2.2 pre) (suffixStage J (512*h) k))
    (hd : depth+width h J+10 ≤ lim.depth) :
    Meets lim LightReportingSuffixQueryHost.program 30 depth
      [width h J,sourceCut h J,suffixStage J (512*h) k,k*h,
        subsetMask (leftPrefix k (prefixRows (J := J) pre)),k*h,
        subsetMask (rightPrefix k (outputRows w.2.2) (prefixRows (J := J) pre)),
        suffixStage J (512*h) k,k*(512*h),residualSize h J k,subsetMask (querySet k (outputRows w.2.2)),
        t,baseL,baseR,boxCut,boxBase,maskBase,work]
      μ (LightReportingSuffixQueryHost.time (width h J) (suffixStage J (512*h) k) (residualSize h J k) t)
      (fun r μ' =>
        r = (prefixQuery (rawOn h J pMod shift (A ×ˢ (B ×ˢ C)) a b c) w k pre : ℤ) ∧
        KeptBut μ μ' work maskBase (LightSparseQuery.queryItems (residualSize h J k) t)) := by
  have hQ : ∀ i, (outputRows w.2.2 i).card = 2*h :=
    fun i => LayerCounts.mem_vertices.mp (w.2.2 i).2.property
  have hu : ∀ i ∈ prefixIndices J k,
      prefixRows (J := J) pre i ⊆ outputRows w.2.2 i ∧ (prefixRows (J := J) pre i).card = h := by
    intro i hi
    exact hp.2 i (mem_prefixIndices.mp hi)
  have hLc := leftPrefix_card hk (prefixRows (J := J) pre) (fun i hi => (hu i hi).2)
  have hRc := rightPrefix_card hk (outputRows w.2.2) (prefixRows (J := J) pre) hQ hu
  have hQc : (localQuery hk (outputRows w.2.2)).card = residualSize h J k := localQuery_card hk _ hQ
  have hlocal := lift_localQuery hk (outputRows w.2.2)
  have hc := LightReportingSuffixQueryHost.program_meets (d := depth) (μ := μ) (cut := sourceCut h J)
    (block_fit hk) (localQuery hk (outputRows w.2.2))
    (leftPrefix k (prefixRows (J := J) pre))
    (rightPrefix k (outputRows w.2.2) (prefixRows (J := J) pre))
    (leftSource pMod B b w.2.2) (rightSource pMod shift C c w.2.2)
    hw (sourceCut_le_width h J) (suffixStage_le J (512*h) k) hdataL hdataR hdataBox
    (by simpa only [hQc] using hmasks) hspace hword (by simpa only [hQc, suffixStage] using hvalueWord)
    (by simpa only [hQc] using ht) (by simpa only [hQc] using hboxCut) (by simpa only [hQc] using hflags)
    (by rw [hlocal]; exact leftPrefix_disjoint_query k _ _)
    (by rw [hlocal]; exact rightPrefix_disjoint_query k _ _)
    (by rw [hlocal]; exact left_union_card_le hk _ _ hQ (fun i hi => (hu i hi).2))
    (by rw [hlocal]; exact right_union_card_le hk _ _ hQ hu)
    (fun S _ => leftSource_abs_le pMod B b w.2.2 S)
    (fun S _ => rightSource_abs_le pMod shift C c w.2.2 S)
    hstoredL hstoredR hstoredBox hd
  rw [hLc,hRc,hQc,hlocal] at hc
  exact hc.mono le_rfl (fun r μ' ⟨hr,hkeep⟩ =>
    ⟨hr.trans (queryValue_eq_prefixQuery pMod shift A B C a b c w pre hk hp hkey),hkeep⟩)

theorem time_bound {h J k t : ℕ} (ht : t ≤ residualSize h J k+1) :
    LightReportingSuffixQueryHost.time (width h J) (suffixStage J (512*h) k) (residualSize h J k) t ≤
      18000*(width h J+1)^3*(LightSparseQuery.queryItems (residualSize h J k) t+1) :=
  LightReportingSuffixQueryHost.time_bound (suffixStage_le J (512*h) k)
    LightReportingSuffixBoxes.residual_le_suffix ht

end ThreeSum.LightReportingSuffixQueryIndexed
end

section
/-! unit: Submission.ThreeSum.ReportingHostCatalogSelection (from Submission/Submission/ThreeSum/ReportingHostCatalogSelection.lean) -/

/-!
# Exact original valid-prefix selection from the complete physical catalog

The index is a proof witness for the actual unique stored mask pair. It is not
an argument supplied to the querying machine: the physical sorted lookup
recovers it from the two original prefix masks.
-/

namespace ThreeSum.ReportingHostCatalogSelection

open Light ThreeSum.SubsetAddress ThreeSum.LightPascal
open BlockRows BlockForced BlockEncoding BlockIndexedQuery StoredReporting
open GlobalEncoding LocalCoverBounds RawIncidences RawReporting RawPrefixCounts LightBlockQuery
open ReportingHostSuffix ReportingHostPrefixCatalog ReportingHostPrefixOrder
open LightReportingPrefixCatalog LightReportingSuffixCatalog

theorem original_index {h J k : ℕ} (hk : k ≤ J) (q : GlobalOutput h J)
    (pre : List (Finset (Fin (512*h)))) (hp : ValidPrefix q k pre) :
    ∃ i < count h k,
      preL h J k i = leftPrefix k (prefixRows (J := J) pre) ∧
      preR h J k i = rightPrefix k (outputRows q) (prefixRows (J := J) pre) := by
  obtain ⟨i,hi,hL,hR⟩ := exists_index (J := J) (ofValidPrefix hk q pre hp)
  exact ⟨i,by simpa only [count_eq_length] using hi,
    hL.trans (leftSet_ofValidPrefix hk q pre hp),
    hR.trans (rightSet_ofValidPrefix hk q pre hp)⟩

variable {β γ : Type*} [Fintype β] [Fintype γ] [DecidableEq β] [DecidableEq γ]

theorem selected_leaf {h J k i : ℕ} (hk : k ≤ J)
    (P shift : ℤ) (B : Finset β) (C : Finset γ) (b : β → ℤ) (c : γ → ℤ)
    (o : Occurrences h J) (q : GlobalOutput h J)
    (pre : List (Finset (Fin (512*h)))) (ho : outputOccurrences q = o)
    (hL : preL h J k i = leftPrefix k (prefixRows (J := J) pre))
    (hR : preR h J k i = rightPrefix k (outputRows q) (prefixRows (J := J) pre)) :
    leafWeight (block_fit hk) (leftSourceOf o P B b) (rightSourceOf o P shift C c)
      (suffixStage J (512*h) k) (preL h J k i) (preR h J k i) =
      LightReportingSuffixBoxes.localLeaf hk P shift B C b c q pre := by
  unfold LightReportingSuffixBoxes.localLeaf
  rw [hL,hR,leftSource_eq,rightSource_eq,ho]
  rfl

theorem selected_box {μ : ℕ → ℤ} {h J k i boxCut boxBase : ℕ} (hk : k ≤ J)
    (P shift : ℤ) (B : Finset β) (C : Finset γ) (b : β → ℤ) (c : γ → ℤ)
    (o : Occurrences h J) (q : GlobalOutput h J)
    (pre : List (Finset (Fin (512*h)))) (ho : outputOccurrences q = o)
    (hi : i < count h k)
    (hL : preL h J k i = leftPrefix k (prefixRows (J := J) pre))
    (hR : preR h J k i = rightPrefix k (outputRows q) (prefixRows (J := J) pre))
    (hboxes : ∀ j < count h k, LightBoxStages.StoredThrough μ
      (boxBase+j*stride (suffixStage J (512*h) k) boxCut) boxCut
      (leafWeight (block_fit hk) (leftSourceOf o P B b) (rightSourceOf o P shift C c)
        (suffixStage J (512*h) k) (preL h J k j) (preR h J k j))
      (suffixStage J (512*h) k)) :
    LightBoxStages.StoredThrough μ (boxBase+i*stride (suffixStage J (512*h) k) boxCut)
      boxCut (LightReportingSuffixBoxes.localLeaf hk P shift B C b c q pre)
      (suffixStage J (512*h) k) := by
  rw [← selected_leaf hk P shift B C b c o q pre ho hL hR]
  exact hboxes i hi

theorem selected_box_end {N i boxBase boxCut V upper : ℕ} (hi : i < N)
    (hboxes : boxBase+N*stride V boxCut ≤ upper) :
    boxBase+i*stride V boxCut+(V+1)*downsetCap V boxCut ≤ upper := by
  have hm := Nat.mul_le_mul_right (stride V boxCut) (show i+1 ≤ N by omega)
  have hm' : i*stride V boxCut+stride V boxCut ≤ N*stride V boxCut := by
    simpa only [Nat.add_mul,Nat.one_mul] using hm
  change boxBase+i*stride V boxCut+stride V boxCut ≤ upper
  omega

end ThreeSum.ReportingHostCatalogSelection
end

section
/-! unit: Submission.ThreeSum.LightReportingCatalogLookup (from Submission/Submission/ThreeSum/LightReportingCatalogLookup.lean) -/

/-!
# Actual logarithmic lookup of an original prefix-catalog index

The program constructs its own powers, forms the physical query pair key,
performs division-free binary search over the sorted packed records, and
uses the benchmark's binary remainder algorithm to recover the original
catalog position. No full-catalog scan or index oracle occurs.
-/

namespace ThreeSum.LightReportingCatalogLookup

open Light ThreeSum.LightPascal ThreeSum.LightSubsetAddress ReportingHostPackedCatalog

set_option maxHeartbeats 1500000
set_option maxRecDepth 8000

variable {lim : Limits}

def valueBound (W n : ℕ) : ℕ := 2^(2*W)*(n+1)

def word (W n : ℕ) : ℕ :=
  4*valueBound W n+4*(n+1)+n+2^(2*W+2)+2^(W+1)+16

theorem word_components (U n A B : ℕ) :
    U ≤ 4*U+4*(n+1)+n+A+B+16 ∧ A ≤ 4*U+4*(n+1)+n+A+B+16 ∧
    n+A+16 ≤ 4*U+4*(n+1)+n+A+B+16 ∧ 4*U+4*(n+1)+16 ≤ 4*U+4*(n+1)+n+A+B+16 := by omega

theorem word_value (W n : ℕ) : valueBound W n ≤ word W n := (word_components _ _ _ _).1
theorem word_power (W n : ℕ) : 2^(2*W+2) ≤ word W n := (word_components _ _ _ _).2.1
theorem word_search (W n : ℕ) : n+2^((2*W+1)+1)+16 ≤ word W n := (word_components _ _ _ _).2.2.1
theorem word_emod (W n : ℕ) : 4*valueBound W n+4*(n+1)+16 ≤ word W n := (word_components _ _ _ _).2.2.2

def body (pPowers pSearch pEmod : ℕ) : Stmt :=
  (Stmt.seq (
  .call pPowers [v 5,(Expr.op Op.add ((Expr.op Op.mul (k 2 ) ( v 0)) ) ( k 2)),k 2] 6 ) (Stmt.seq (
  .set 7 (M ((Expr.op Op.add (v 5 ) ( v 0)))) ) (Stmt.seq (
  .set 8 ((Expr.op Op.add (((Expr.op Op.mul (((Expr.op Op.add (v 3 ) ( (Expr.op Op.mul (v 7 ) ( v 4))))) ) ( ((Expr.op Op.add (v 1 ) ( k 1)))))) ) ( v 1))) ) (Stmt.seq (
  .call pSearch [v 2,v 1,v 8,v 5,(Expr.op Op.add ((Expr.op Op.mul (k 2 ) ( v 0)) ) ( k 1)),k 0] 9 ) (Stmt.seq (
  .set 10 (M ((Expr.op Op.add (v 2 ) ( (Expr.op Op.sub (v 9 ) ( k 1)))))) ) (
  .call pEmod [v 10,(Expr.op Op.add (v 1 ) ( k 1)),v 5] 0
))))))

def program : Program := [powTableBody,LightBandLookup.searchBody 1,emodBody,body 0 1 2]

def time (W n : ℕ) : ℕ := powTableTime (2*W+2)+LightBandLookup.searchTime (2*W+1)+
  100*(Nat.log 2 (valueBound W n+1)+2)+200

theorem program_meets {μ : ℕ → ℤ} {W n src work i d : ℕ} {S : List ℤ}
    (left right : ℕ → ℕ) (hi : i < n)
    (hw : (lim.space : ℤ) ≤ lim.word)
    (hsrc : src+n ≤ work) (hpowSpace : work+(2*W+2) ≤ lim.space)
    (hemodSpace : work+(Nat.log 2 (valueBound W n+1)+2) ≤ lim.space)
    (hword : (word W n : ℤ) ≤ lim.word)
    (hn : n ≤ 2^(2*W))
    (hboundL : ∀ j < n, left j < 2^W) (hboundR : ∀ j < n, right j < 2^W)
    (hunique : ∀ a < n, ∀ b < n,
      pairKey (2^W) (left a) (right a)=pairKey (2^W) (left b) (right b) → a=b)
    (hperm : S.Perm (codes (fun j => pairKey (2^W) (left j) (right j)) n))
    (hsorted : S.Pairwise (· ≤ ·)) (hseg : Seg μ src S)
    (hd : d+2*W+2 ≤ lim.depth) :
    Meets lim program 3 d [W,n,src,left i,right i,work] μ (time W n)
      (fun r μ' => r = (i : ℤ) ∧ Kept μ μ' work) := by
  let key : ℕ → ℕ := fun j => pairKey (2^W) (left j) (right j)
  let threshold : ℕ := key i*(n+1)+n
  let K := BinarySearch.upperBound (fun j => S.getD j 0) n (threshold : ℤ)
  have hlen : S.length=n := hperm.length_eq.trans (codes_length key n)
  have hkey : key i < 2^(2*W) := by
    simpa only [key,← pow_mul,Nat.mul_comm] using pairKey_lt (hboundL i hi) (hboundR i hi)
  have hthreshold : threshold < valueBound W n := by unfold threshold valueBound; nlinarith
  have hcode : packed key n i < valueBound W n := packed_lt hi hkey
  have hUword : (valueBound W n : ℤ) ≤ lim.word :=
    (Int.ofNat_le.mpr (word_value W n)).trans hword
  have hthWord : (threshold : ℤ) ≤ lim.word := (Int.ofNat_le.mpr hthreshold.le).trans hUword
  have hcodeWord : (packed key n i : ℤ) ≤ lim.word := (Int.ofNat_le.mpr hcode.le).trans hUword
  have hpowWord : ((2^(2*W+2) : ℕ) : ℤ) ≤ lim.word :=
    (Int.ofNat_le.mpr (word_power W n)).trans hword
  have hpowBound : ∀ j ≤ 2*W+2, ((2^j : ℕ) : ℤ) ≤ lim.word := by
    intro j hj
    exact (Int.ofNat_le.mpr (Nat.pow_le_pow_right (by decide) hj)).trans hpowWord
  have hsearchWord : ((n+2^((2*W+1)+1)+16 : ℕ) : ℤ) ≤ lim.word :=
    (Int.ofNat_le.mpr (word_search W n)).trans hword
  have hEmod : Light.Emod.Pre lim (n+1) (valueBound W n) work :=
    ⟨by omega,hw,by
      have hh := (Int.ofNat_le.mpr (word_emod W n)).trans hword
      simpa only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] using hh,hemodSpace⟩
  have hkeyN : key i ≤ valueBound W n := by unfold valueBound; nlinarith
  have hmulN : 2^W*right i ≤ valueBound W n := by unfold key pairKey at hkeyN; omega
  have hprodN : key i*(n+1) ≤ valueBound W n := by unfold threshold at hthreshold; omega
  have hmulZ : ((2^W : ℕ) : ℤ)*(right i : ℤ) ≤ lim.word :=
    (by exact_mod_cast hmulN : ((2^W : ℕ) : ℤ)*(right i : ℤ) ≤ (valueBound W n : ℤ)).trans hUword
  have hkeyZ : (left i : ℤ)+((2^W : ℕ) : ℤ)*(right i : ℤ) ≤ lim.word :=
    (by exact_mod_cast hkeyN : (left i : ℤ)+((2^W : ℕ) : ℤ)*(right i : ℤ) ≤ (valueBound W n : ℤ)).trans hUword
  have hprodZ : ((left i : ℤ)+((2^W : ℕ) : ℤ)*(right i : ℤ))*((n : ℤ)+1) ≤ lim.word :=
    (by exact_mod_cast hprodN :
      ((left i : ℤ)+((2^W : ℕ) : ℤ)*(right i : ℤ))*((n : ℤ)+1) ≤ (valueBound W n : ℤ)).trans hUword
  have hmul0 : 0 ≤ ((2^W : ℕ) : ℤ)*(right i : ℤ) := by positivity
  have hprod0 : 0 ≤ ((left i : ℤ)+((2^W : ℕ) : ℤ)*(right i : ℤ))*((n : ℤ)+1) := by positivity
  have hthZ : ((left i : ℤ)+((2^W : ℕ) : ℤ)*(right i : ℤ))*((n : ℤ)+1)+(n : ℤ) ≤ lim.word := by
    simpa only [threshold,key,pairKey,Nat.cast_add,Nat.cast_mul,Nat.cast_one] using hthWord
  simp only [Nat.cast_pow,Nat.cast_ofNat] at hmulZ hkeyZ hprodZ hmul0 hprod0 hthZ
  have hhit := upperBound_hit hi hunique hperm hsorted
  change 0 < K ∧ K ≤ n ∧ S.getD (K-1) 0 = (packed key n i : ℤ) at hhit
  have hnWidth : n < 2^(2*W+1) := by
    have hp : 0 < 2^(2*W) := Nat.two_pow_pos _
    rw [pow_succ]
    omega
  apply Meets.of_body (p := 3) (by rfl : program[3]? = some (body 0 1 2))
  unfold body time
  have hp := powTable_meets (P := program) (p := 0) (d := d+1) (μ := μ)
    (dst := work) (L := 2*W+2) (b := 2) rfl hw hpowSpace hpowBound
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      first
        | refine Ends.callToThen (hp _ (by omega)) ?_ ?_ ?_ ?_
        | refine Ends.callToThen hp ?_ ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, powTableTime, LightBandLookup.searchTime, ]; first | omega | (ring_nf; omega)) | omega | (simp [powTableTime, LightBandLookup.searchTime] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => omega
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, powTableTime, LightBandLookup.searchTime] <;> omega)
      on_goal -1 => (rintro powRet μ₁ ⟨hpowers,hkeepPowers⟩; try with_unfolding_none refine Ends.skip ?_))
  have hPowers : Powers μ₁ work (2*W+1) := powers_of_segment hpowers
  have hradius := hPowers W (by omega)
  have hradiusN : μ₁ (work+W) = ((2^W : ℕ) : ℤ) := by simpa using hradius
  have hradiusWord := hpowBound W (by omega)
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.setToThen (2^W : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hradius, hradiusN, powTableTime, LightBandLookup.searchTime, ]; first | omega | (ring_nf; omega)) | omega | (simp [hradius, hradiusN, powTableTime, LightBandLookup.searchTime] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, hradius, hradiusN, powTableTime, LightBandLookup.searchTime] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.setToThen (threshold : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, threshold, key, pairKey, powTableTime, LightBandLookup.searchTime, ]; first | omega | (ring_nf; omega)) | omega | (simp [threshold, key, pairKey, powTableTime, LightBandLookup.searchTime] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, threshold, key, pairKey, powTableTime, LightBandLookup.searchTime] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
  have hread : ∀ j < n, μ₁ (src+j) = S.getD j 0 := by
    intro j hj
    exact (hkeepPowers _ (Or.inl (by omega))).trans (hseg.getD (by omega) 0)
  have hsort : ∀ a b, a ≤ b → b < n → S.getD a 0 ≤ S.getD b 0 := by
    simpa only [hlen] using sorted_getD_le hsorted
  have hsearch := LightBandLookup.search_meets (P := program) (pSearch := 1)
    (a := src) (n := n) (powers := work) (W := 2*W+1) (x := (threshold : ℤ)) rfl μ₁
    (fun j => S.getD j 0) K hw (hsrc.trans (by omega)) (by omega) hsearchWord hread hPowers
    (BinarySearch.upperBound_correct _ _ _ hsort) (2*W+1) 0 le_rfl (by omega)
    (by omega) (d+1) (by omega)
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      first
        | refine Ends.callToThen (hsearch _ (by omega)) ?_ ?_ ?_ ?_
        | refine Ends.callToThen hsearch ?_ ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, threshold, powTableTime, LightBandLookup.searchTime, ]; first | omega | (ring_nf; omega)) | omega | (simp [threshold, powTableTime, LightBandLookup.searchTime] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => omega
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, threshold, powTableTime, LightBandLookup.searchTime] <;> omega)
      on_goal -1 => (rintro found μ₂ ⟨hfound,hmem⟩; try with_unfolding_none refine Ends.skip ?_))
  subst μ₂
  have hreadHit : μ₁ (src+(K-1)) = (packed key n i : ℤ) :=
    (hread _ (by omega)).trans hhit.2.2
  have hreadHitZ : μ₁ (((src : ℤ)+(K : ℤ)-1).toNat) = (packed key n i : ℤ) := by
    have ha : ((src : ℤ)+(K : ℤ)-1).toNat = src+(K-1) := by omega
    rw [ha]
    exact hreadHit
  have hreadHitSub : μ₁ (src+K-1) = (packed key n i : ℤ) := by
    have ha : src+K-1 = src+(K-1) := by omega
    rw [ha]
    exact hreadHit
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.setToThen (packed key n i : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hfound, hreadHit, hreadHitZ, hreadHitSub, powTableTime, LightBandLookup.searchTime, ]; first | omega | (ring_nf; omega)) | omega | (simp [hfound, hreadHit, hreadHitZ, hreadHitSub, powTableTime, LightBandLookup.searchTime] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, hfound, hreadHit, hreadHitZ, hreadHitSub, powTableTime, LightBandLookup.searchTime, show ((src : ℤ) + ((K : ℤ) - 1)) = ((src : ℤ) + (K : ℤ) - 1) from by ring] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
  have hem := emod_meets (P := program) (p := 2) (d := d+1) (μ := μ₁)
    (x := (packed key n i : ℤ)) rfl hEmod (by simpa only [Int.abs_natCast] using (Int.ofNat_le.mpr hcode.le))
  have hemTime : emodTime (packed key n i : ℤ).natAbs (n+1) ≤
      100*(Nat.log 2 (valueBound W n+1)+2) := by
    have hh := emodRounds_le (M := n+1) hcode.le
    simpa only [Int.natAbs_natCast,emodTime] using
      (show 43*emodRounds (packed key n i) (n+1)+34 ≤ 100*(Nat.log 2 (valueBound W n+1)+2) by omega)
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      first
        | refine Ends.callToThen ((hem.mono_time hemTime) _ (by omega)) ?_ ?_ ?_ ?_
        | refine Ends.callToThen (hem.mono_time hemTime) ?_ ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, powTableTime, LightBandLookup.searchTime, ]; first | omega | (ring_nf; omega)) | omega | (simp [powTableTime, LightBandLookup.searchTime] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => omega
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, powTableTime, LightBandLookup.searchTime] <;> omega)
      on_goal -1 => (rintro index μ₃ ⟨hindex,hkeepEmod⟩; try with_unfolding_none refine Ends.skip ?_))
  refine ⟨hindex.trans (packed_emod hi),?_⟩
  intro j hj
  exact (hkeepEmod j hj).trans (hkeepPowers j (Or.inl hj))

end ThreeSum.LightReportingCatalogLookup
end

section
/-! unit: Submission.ThreeSum.ReportingHostCatalogIndexCosts (from Submission/Submission/ThreeSum/ReportingHostCatalogIndexCosts.lean) -/

/-!
# The actual sorted index stays within polynomial mask-width overhead

Complete prefix catalogs have at most 2^(2W) records. This bounds both the
merge-sort logarithm and the binary-remainder scratch/time by the mask width,
so lookup contributes no linear factor in the catalog size to a query.
-/

namespace ThreeSum.ReportingHostCatalogIndexCosts

open Light ThreeSum.LightPascal

set_option maxHeartbeats 300000

theorem valueBound_le {W n : ℕ} (hn : n ≤ 2^(2*W)) :
    LightReportingCatalogLookup.valueBound W n ≤ 2^(4*W+1) := by
  have hp : 0 < 2^(2*W) := Nat.two_pow_pos _
  have hn' : n+1 ≤ 2^(2*W+1) := by
    calc
      n+1 ≤ 2^(2*W)+2^(2*W) := by omega
      _ = 2^(2*W+1) := by ring
  calc
    _ ≤ 2^(2*W)*2^(2*W+1) := Nat.mul_le_mul_left _ hn'
    _ = 2^(4*W+1) := by rw [← pow_add]; congr 1; omega

theorem valueBound_add_one_le {W n : ℕ} (hn : n ≤ 2^(2*W)) :
    LightReportingCatalogLookup.valueBound W n+1 ≤ 2^(4*W+2) := by
  have hb := valueBound_le hn
  have hp : 0 < 2^(4*W+1) := Nat.two_pow_pos _
  calc
    _ ≤ 2^(4*W+1)+2^(4*W+1) := by omega
    _ = 2^(4*W+2) := by ring

theorem remainder_log_le {W n : ℕ} (hn : n ≤ 2^(2*W)) :
    Nat.log 2 (LightReportingCatalogLookup.valueBound W n+1) ≤ 4*W+2 :=
  (Nat.log_le_clog _ _).trans (Nat.clog_le_of_le_pow (valueBound_add_one_le hn))

theorem sort_clog_le {W n : ℕ} (hn : n ≤ 2^(2*W)) : Nat.clog 2 n ≤ 2*W :=
  Nat.clog_le_of_le_pow hn

theorem lookup_time_le {W n : ℕ} (hn : n ≤ 2^(2*W)) :
    LightReportingCatalogLookup.time W n ≤ 1000*(W+1) := by
  have hh := remainder_log_le hn
  unfold LightReportingCatalogLookup.time powTableTime LightBandLookup.searchTime
  omega

theorem index_setup_time_le {W n : ℕ} (hn : n ≤ 2^(2*W)) :
    LightReportingSortedCatalog.time W n ≤ 1000*(W+1)*(n+1) := by
  have ht := LightReportingSortedCatalog.time_bound W n
  have hc := sort_clog_le hn
  have hm := Nat.mul_le_mul_left (200*(n+1)) (Nat.add_le_add_right hc 1)
  nlinarith

theorem prefix_lookup_time_le {h J k : ℕ} (hk : k ≤ J) :
    LightReportingCatalogLookup.time (J*(512*h)) (LightReportingPrefixCatalog.count h k) ≤
      1000*(J*(512*h)+1) :=
  lookup_time_le (ReportingHostPackedCatalog.prefix_count_le_pow hk)

theorem prefix_index_setup_time_le {h J k : ℕ} (hk : k ≤ J) :
    LightReportingSortedCatalog.time (J*(512*h)) (LightReportingPrefixCatalog.count h k) ≤
      1000*(J*(512*h)+1)*(LightReportingPrefixCatalog.count h k+1) :=
  index_setup_time_le (ReportingHostPackedCatalog.prefix_count_le_pow hk)

end ThreeSum.ReportingHostCatalogIndexCosts
end

section
/-! unit: Submission.ThreeSum.LightReportingCatalogQuery (from Submission/Submission/ThreeSum/LightReportingCatalogQuery.lean) -/

/-!
# Actual indexed suffix-box query with exact original raw-count semantics

The machine recovers the complete-catalog index from the two physical prefix
masks, reads its stored box pointer, and executes the suffix-local sparse
query. The original prefix is used only to state and prove its specification;
neither a catalog position nor a table pointer is supplied to this machine.
-/

namespace ThreeSum.LightReportingCatalogQuery

open Light Finset ThreeSum.SubsetAddress ThreeSum.LightPascal
open BlockRows BlockForced BlockEncoding BlockIndexedQuery StoredReporting
open GlobalEncoding LocalCoverBounds RawIncidences RawReporting RawPrefixCounts LightBlockQuery
open ReportingHostSuffix ReportingHostPrefixCatalog ReportingHostPrefixOrder
open LightReportingPrefixCatalog LightReportingSuffixCatalog ReportingHostCatalogSelection

set_option maxHeartbeats 1800000
set_option maxRecDepth 8000

variable {lim : Limits}
variable {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
  [DecidableEq α] [DecidableEq β] [DecidableEq γ]

def body (pLookup pQuery : ℕ) : Stmt :=
  (Stmt.seq (
  .call pLookup [v 0,v 17,v 15,v 4,v 6,v 19] 20 ) (Stmt.seq (
  .set 21 (M ((Expr.op Op.add (v 16 ) ( v 20)))) ) (
  .call pQuery [v 0,v 1,v 2,v 3,v 4,v 5,v 6,v 7,v 8,v 9,v 10,v 11,v 12,v 13,v 14,v 21,v 18,v 19] 0
)))

def program : Program :=
  ReportingHostRelocation.program LightReportingCatalogLookup.program LightReportingSuffixQueryHost.program ++
    [body 3 34]

def time (h J k t : ℕ) : ℕ :=
  LightReportingCatalogLookup.time (width h J) (count h k)+
    LightReportingSuffixQueryHost.time (width h J) (suffixStage J (512*h) k) (residualSize h J k) t+100

theorem program_meets
    {μ : ℕ → ℤ} {h J k t baseL baseR boxCut boxBase indexBase ptrBase maskBase work depth : ℕ}
    (pMod shift : ℤ) (A : Finset α) (B : Finset β) (C : Finset γ)
    (a : α → ℤ) (b : β → ℤ) (c : γ → ℤ) (w : Wanted h J α)
    (pre : List (Finset (Fin (512*h)))) (hk : k ≤ J) (hp : ValidPrefix w.2.2 k pre)
    (hkey : w.1 ∈ A ∧ globalModulus h J ∣
      (a w.1 % pMod+lift w.2.1*pMod+shift)-globalKey w.2.2)
    (hw : (lim.space : ℤ) ≤ lim.word)
    (hdataL : baseL+(width h J+1)*downsetCap (width h J) (sourceCut h J) ≤ maskBase)
    (hdataR : baseR+(width h J+1)*downsetCap (width h J) (sourceCut h J) ≤ maskBase)
    (hindex : indexBase+count h k ≤ maskBase) (hptr : ptrBase+count h k ≤ maskBase)
    (hboxesEnd : boxBase+count h k*stride (suffixStage J (512*h) k) boxCut ≤ maskBase)
    (hmasks : maskBase+LightSparseQuery.queryItems (residualSize h J k) t ≤ work)
    (hspace : work+1+tableSize (width h J)+(width h J+1) ≤ lim.space)
    (hpowSpace : work+(2*width h J+2) ≤ lim.space)
    (hemodSpace : work+(Nat.log 2 (LightReportingCatalogLookup.valueBound (width h J) (count h k)+1)+2) ≤ lim.space)
    (hword : (((width h J+1)*2^(width h J+1) : ℕ) : ℤ) ≤ lim.word)
    (hlookupWord : (LightReportingCatalogLookup.word (width h J) (count h k) : ℤ) ≤ lim.word)
    (hvalueWord : (LightSparseQuery.magnitudeBound (suffixStage J (512*h) k) (suffixStage J (512*h) k)
      (residualSize h J k) t B.card C.card : ℤ) ≤ lim.word)
    (ht : t ≤ residualSize h J k+1) (hboxCut : boxCut ≤ residualSize h J k)
    (hflags : residualSize h J k-t ≤ boxCut)
    (hstoredL : LightZetaStages.StoredThrough μ baseL (sourceCut h J)
      (leftSource pMod B b w.2.2) (width h J))
    (hstoredR : LightZetaStages.StoredThrough μ baseR (sourceCut h J)
      (rightSource pMod shift C c w.2.2) (width h J))
    (hindexData : ∃ S : List ℤ, Seg μ indexBase S ∧
      S.Perm (ReportingHostPackedCatalog.codes (ReportingHostPackedCatalog.prefixKey h J k) (count h k)) ∧
      S.Pairwise (· ≤ ·))
    (hptrs : SegN μ ptrBase (List.ofFn fun i : Fin (count h k) =>
      boxBase+i.val*stride (suffixStage J (512*h) k) boxCut))
    (hboxes : ∀ i < count h k, LightBoxStages.StoredThrough μ
      (boxBase+i*stride (suffixStage J (512*h) k) boxCut) boxCut
      (leafWeight (block_fit hk) (leftSource pMod B b w.2.2) (rightSource pMod shift C c w.2.2)
        (suffixStage J (512*h) k) (preL h J k i) (preR h J k i))
      (suffixStage J (512*h) k))
    (hd : depth+2*width h J+12 ≤ lim.depth) :
    Meets lim program 35 depth
      [width h J,sourceCut h J,suffixStage J (512*h) k,k*h,
        subsetMask (leftPrefix k (prefixRows (J := J) pre)),k*h,
        subsetMask (rightPrefix k (outputRows w.2.2) (prefixRows (J := J) pre)),
        suffixStage J (512*h) k,k*(512*h),residualSize h J k,subsetMask (querySet k (outputRows w.2.2)),
        t,baseL,baseR,boxCut,indexBase,ptrBase,count h k,maskBase,work]
      μ (time h J k t)
      (fun r μ' =>
        r = (prefixQuery (rawOn h J pMod shift (A ×ˢ (B ×ˢ C)) a b c) w k pre : ℤ) ∧
        KeptBut μ μ' work maskBase (LightSparseQuery.queryItems (residualSize h J k) t)) := by
  obtain ⟨i,hi,hL,hR⟩ := original_index hk w.2.2 pre hp
  obtain ⟨S,hseg,hperm,hsorted⟩ := hindexData
  have hEnd := selected_box_end hi hboxesEnd
  have hstoredBox := selected_box hk pMod shift B C b c (outputOccurrences w.2.2) w.2.2 pre
    rfl hi hL hR hboxes
  have hreadPtr : μ (ptrBase+i) = (boxBase+i*stride (suffixStage J (512*h) k) boxCut : ℕ) := by
    have hp := hptrs.getElem (i := i) (by simpa only [List.length_ofFn] using hi)
    simpa only [List.getElem_ofFn,Nat.cast_add,Nat.cast_mul] using hp
  apply Meets.of_body (p := 35) (by rfl : program[35]? = some (body 3 34))
  unfold body time
  have hl := ((LightReportingCatalogLookup.program_meets (d := depth+1) (μ := μ)
    (fun j => subsetMask (preL h J k j)) (fun j => subsetMask (preR h J k j)) hi
    hw (hindex.trans (by omega)) hpowSpace hemodSpace hlookupWord
    (ReportingHostPackedCatalog.prefix_count_le_pow hk)
    (fun j _ => (subsetMask_isMask (preL h J k j)).1)
    (fun j _ => (subsetMask_isMask (preR h J k j)).1)
    (ReportingHostPackedCatalog.prefixKey_unique hk) hperm hsorted hseg (by omega)).append
      (LightReportingSuffixQueryHost.program.map
        (ReportingHostRelocation.relocate LightReportingCatalogLookup.program.length))).append [body 3 34]
  rw [hL,hR] at hl
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      first
        | refine Ends.callToThen (hl _ (by omega)) ?_ ?_ ?_ ?_
        | refine Ends.callToThen hl ?_ ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, LightReportingCatalogLookup.time, LightReportingSuffixQueryHost.time, ]; first | omega | (ring_nf; omega)) | omega | (simp [LightReportingCatalogLookup.time, LightReportingSuffixQueryHost.time] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => omega
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, LightReportingCatalogLookup.time, LightReportingSuffixQueryHost.time] <;> omega)
      on_goal -1 => (rintro index μ₁ ⟨hfound,hkeepLookup⟩; try with_unfolding_none refine Ends.skip ?_))
  have hread : μ₁ (ptrBase+i) = (boxBase+i*stride (suffixStage J (512*h) k) boxCut : ℕ) :=
    (hkeepLookup _ (by omega)).trans hreadPtr
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.setToThen (boxBase+i*stride (suffixStage J (512*h) k) boxCut : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hfound, hread, LightReportingCatalogLookup.time, LightReportingSuffixQueryHost.time, ]; first | omega | (ring_nf; omega)) | omega | (simp [hfound, hread, LightReportingCatalogLookup.time, LightReportingSuffixQueryHost.time] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, hfound, hread, LightReportingCatalogLookup.time, LightReportingSuffixQueryHost.time] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
  have hsourceL := LightSignedLeafBatch.storedThrough_of_on hstoredL
    (by intro j _ hj; exact hkeepLookup j ((hj.trans_le hdataL).trans_le (by omega)))
  have hsourceR := LightSignedLeafBatch.storedThrough_of_on hstoredR
    (by intro j _ hj; exact hkeepLookup j ((hj.trans_le hdataR).trans_le (by omega)))
  have hlocalBox := ReportingHostQueryBounds.boxStored_of_on hstoredBox
    (by intro j _ hj; exact hkeepLookup j (by omega))
  have hq := (ReportingHostRelocation.meets
    (LightReportingSuffixQueryIndexed.program_meets (depth := depth+1) (μ := μ₁)
      pMod shift A B C a b c w pre hk hp hkey hw hdataL hdataR hEnd hmasks hspace
      hword hvalueWord ht hboxCut hflags hsourceL hsourceR hlocalBox (by omega))
    LightReportingCatalogLookup.program).append [body 3 34]
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      first
        | refine Ends.callToThen (hq _ (by omega)) ?_ ?_ ?_ ?_
        | refine Ends.callToThen hq ?_ ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, LightReportingCatalogLookup.time, LightReportingSuffixQueryHost.time, ]; first | omega | (ring_nf; omega)) | omega | (simp [LightReportingCatalogLookup.time, LightReportingSuffixQueryHost.time] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => omega
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, LightReportingCatalogLookup.time, LightReportingSuffixQueryHost.time] <;> omega)
      on_goal -1 => (rintro result μ₂ ⟨hresult,hkeepQuery⟩; try with_unfolding_none refine Ends.skip ?_))
  refine ⟨hresult,?_⟩
  intro j hj
  exact (hkeepQuery j hj).trans (hkeepLookup j hj.1)

theorem time_bound {h J k t : ℕ} (hk : k ≤ J) (ht : t ≤ residualSize h J k+1) :
    time h J k t ≤
      20000*(width h J+1)^3*(LightSparseQuery.queryItems (residualSize h J k) t+1) := by
  have hl := ReportingHostCatalogIndexCosts.prefix_lookup_time_le (h := h) hk
  have hq := LightReportingSuffixQueryIndexed.time_bound (h := h) (J := J) (k := k) ht
  have hbase : width h J+1 ≤ (width h J+1)^3 := Nat.le_self_pow (by omega) _
  have hm : (width h J+1)^3 ≤ (width h J+1)^3*(LightSparseQuery.queryItems (residualSize h J k) t+1) :=
    Nat.le_mul_of_pos_right _ (by omega)
  have hpos : 1 ≤ (width h J+1)^3*(LightSparseQuery.queryItems (residualSize h J k) t+1) :=
    Nat.one_le_iff_ne_zero.mpr (by positivity)
  change LightReportingCatalogLookup.time (width h J) (count h k) ≤ 1000*(width h J+1) at hl
  unfold time
  nlinarith

end ThreeSum.LightReportingCatalogQuery
end


