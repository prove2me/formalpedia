-- Prove2me | Definitions.hex_70.hex_5b.Def_WSubmissionWeightedLightEnumeration
-- name    : WSubmissionWeightedLightEnumeration
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-14T08:32:50.205085+00:00
-- url     : https://prove2.me/theorems/705b1cf6-8e99-5b3f-b831-cc68f0bcec03
-- title:
--   W module Submission.Weighted.LightEnumeration
-- statement:
--   Deterministic integer 3SUM in O(n^1.9202794081847461) word-RAM time: a single word-RAM program decides 3SUM on every instance, and for every kappa its running time is O(n^r) with r = 19202794081847461/10^16 on inputs of polynomial magnitude, for all sufficiently large word sizes. The internal threshold is 1920279408184742288378697551909589122/10^36, strictly below the stated rational. mvp593/math 3sum.
-- source:
--   mvp593/math 3sum/publish (Apache-2.0; Wang Jiong-han weighted cache, c0ldzy17/floration ternary construction, Wharton/Bojnal; benchmark Alman-Vassilevska Williams via Anthropic). Lean v4.33.1 native. Internal exponent 1920279408184742288378697551909589122/10^36; mission specialization at 19202794081847461/10^16 by norm_num.

import Definitions.hex_96.hex_30.Def_WSubmissionThreeSumLightSubsetEnumeration
import Definitions.hex_4e.hex_af.Def_WSubmissionWeightedAddresses
import Definitions.hex_6a.hex_7b.Def_WSubmissionThreeSumApspLangRegions
import Definitions.hex_53.hex_1b.Def_WSubmissionThreeSumLightSubsetAddress
import Definitions.hex_da.hex_1a.Def_WSubmissionWeightedEnumeration
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
/-
Adapted from c0ldzy17/Joshua Wharton, proof-factory/3sum-bound,
commit 8af82141280754b0c46d3dacb926426265da6f99. Apache-2.0.
Local change: cache digit costs (0,1705524319087108937388754,3413539902549447179746664); ordinary algebraic rank unchanged.
-/

/-! Output-sensitive enumeration of canonical ternary bank addresses in Light. -/

namespace ThreeSum.LightCacheEnumeration
set_option maxRecDepth 20000
attribute [local irreducible] Nat.sub Nat.add Nat.mul

set_option maxHeartbeats 8000000

open Light ThreeSum.WeightedEnumeration ThreeSum.WeightedAddresses
open ThreeSum.LightSubsetAddress

variable {lim : Limits} {P : Program}

def output (N T pref : ℕ) : List ℤ :=
  (codes N T).map (fun a => ((pref+a : ℕ) : ℤ))

@[simp] theorem output_length (N T pref : ℕ) :
    (output N T pref).length = (codes N T).length := by simp [output]

@[simp] theorem output_zero (T pref : ℕ) : output 0 T pref = [pref] := by
  simp [output,codes]

theorem digits_low {T : ℕ} (hT : T < 1705524319087108937388754) : digits T = [0] := by
  simp [digits,List.range_succ,digitCost,show ¬1705524319087108937388754≤T by omega,show ¬3413539902549447179746664≤T by omega]
theorem digits_mid {T : ℕ} (hT : 1705524319087108937388754 ≤ T) (hT' : T < 3413539902549447179746664) : digits T = [0,1] := by
  simp [digits,List.range_succ,digitCost,hT,show ¬3413539902549447179746664≤T by omega]
theorem digits_full {T : ℕ} (hT : 3413539902549447179746664 ≤ T) : digits T = [0,1,2] := by
  simp [digits,List.range_succ,digitCost,hT,show 1705524319087108937388754≤T by omega]

theorem output_succ_low {T : ℕ} (hT : T < 1705524319087108937388754) (N pref : ℕ) :
    output (N+1) T pref = output N T pref := by
  simp [output,codes,digits_low hT,digitCode]
theorem output_succ_mid {T : ℕ} (hT : 1705524319087108937388754 ≤ T) (hT' : T < 3413539902549447179746664) (N pref : ℕ) :
    output (N+1) T pref = output N T pref ++ output N (T-1705524319087108937388754) (pref+4^N) := by
  simp [output,codes,digits_mid hT hT',digitCode,List.map_append,List.map_map,
    Function.comp_def,Nat.add_assoc]
theorem output_succ_full {T : ℕ} (hT : 3413539902549447179746664 ≤ T) (N pref : ℕ) :
    output (N+1) T pref = output N T pref ++
      output N (T-1705524319087108937388754) (pref+4^N) ++ output N (T-3413539902549447179746664) (pref+3*4^N) := by
  simp [output,codes,digits_full hT,digitCode,List.map_append,List.map_map,
    Function.comp_def,Nat.add_assoc,List.append_assoc]

theorem visits_low_succ {T : ℕ} (hT : T < 1705524319087108937388754) (N : ℕ) :
    visits (N+1) T = 1+visits N T := by simp [visits,digits_low hT]
theorem visits_mid_succ {T : ℕ} (hT : 1705524319087108937388754 ≤ T) (hT' : T < 3413539902549447179746664) (N : ℕ) :
    visits (N+1) T = 1+visits N T+visits N (T-1705524319087108937388754) := by
  simp [visits,digits_mid hT hT',Nat.add_assoc]
theorem visits_full_succ {T : ℕ} (hT : 3413539902549447179746664 ≤ T) (N : ℕ) :
    visits (N+1) T = 1+visits N T+visits N (T-1705524319087108937388754)+visits N (T-3413539902549447179746664) := by
  simp [visits,digits_full hT,Nat.add_assoc]
theorem visits_pos (N T : ℕ) : 1 ≤ visits N T := by cases N <;> simp [visits]
theorem visits_child0 (N T : ℕ) : 1+visits N T ≤ visits (N+1) T := by
  by_cases hl : T<1705524319087108937388754
  · simp [visits_low_succ hl]
  · by_cases hm : T<3413539902549447179746664
    · simp [visits_mid_succ (by omega : 1705524319087108937388754≤T) hm] <;> omega
    · simp [visits_full_succ (by omega : 3413539902549447179746664≤T)] <;> omega
theorem visits_child01 {T : ℕ} (hT : 1705524319087108937388754 ≤ T) (N : ℕ) :
    1+visits N T+visits N (T-1705524319087108937388754) ≤ visits (N+1) T := by
  by_cases hm : T<3413539902549447179746664
  · simp [visits_mid_succ hT hm]
  · simp [visits_full_succ (by omega : 3413539902549447179746664≤T)] <;> omega

theorem codes_child0 (N T : ℕ) : (codes N T).length ≤ (codes (N+1) T).length := by
  by_cases hl : T<1705524319087108937388754
  · simp [codes,digits_low hl,digitCode]
  · by_cases hm : T<3413539902549447179746664
    · simp [codes,digits_mid (by omega : 1705524319087108937388754≤T) hm,digitCode]
    · simp [codes,digits_full (by omega : 3413539902549447179746664≤T),digitCode]
theorem codes_child01 {T : ℕ} (hT : 1705524319087108937388754≤T) (N : ℕ) :
    (codes N T).length+(codes N (T-1705524319087108937388754)).length ≤ (codes (N+1) T).length := by
  by_cases hm : T<3413539902549447179746664
  · simp [codes,digits_mid hT hm,digitCode]
  · simp [codes,digits_full (by omega : 3413539902549447179746664≤T),digitCode] <;> omega

theorem pow_two_even (N : ℕ) : 2^(2*N) = 4^N := by
  rw [pow_mul]
  norm_num

/-- Arguments: remaining trits, rank cutoff, prefix, output base, powers-of-two base. -/
def body (pSelf : ℕ) : Stmt :=
  .ite (v 0 <' k 1)
    (.store (v 3) (v 2) ;; .set 0 (k 1))
    (.set 5 (v 0 -' k 1) ;;
      .call pSelf [v 5,v 1,v 2,v 3,v 4] 6 ;;
      .ite (v 1 <' k 1705524319087108937388754)
        (.set 0 (v 6))
        (.call pSelf [v 5,v 1 -' k 1705524319087108937388754,
          v 2 +' M (v 4 +' k 2 *' v 5),v 3 +' v 6,v 4] 7 ;;
          .ite (v 1 <' k 3413539902549447179746664)
            (.set 0 (v 6 +' v 7))
            (.call pSelf [v 5,v 1 -' k 3413539902549447179746664,
              v 2 +' k 3 *' M (v 4 +' k 2 *' v 5),v 3 +' v 6 +' v 7,v 4] 8 ;;
              .set 0 (v 6 +' v 7 +' v 8))))

def time (N T : ℕ) : ℕ := 300*visits N T

theorem time_bound (N T : ℕ) :
    time N T ≤ 300*((N+1)*(codes N T).length) := by
  exact Nat.mul_le_mul_left 300 (visits_le_codes N T)

theorem meets {pEnum W powers : ℕ}
    (hprog : P[pEnum]? = some (body pEnum))
    (hw : (lim.space : ℤ) ≤ lim.word)
    (hspace : powers+(2*W+1) ≤ lim.space)
    (hword : ((4^(W+1) : ℕ) : ℤ) ≤ lim.word)
    (hcontrol : ((3413539902549447179746664*W+3413539902549447179746924 : ℕ) : ℤ) ≤ lim.word) :
    ∀ N T pref dst : ℕ, ∀ μ : ℕ → ℤ,
      N ≤ W → T ≤ 3413539902549447179746664*W → pref+4^N ≤ 4^W →
      dst+(codes N T).length ≤ powers → Powers μ powers (2*W) →
      ∀ d, d+N ≤ lim.depth →
      Meets lim P pEnum d [N,T,pref,dst,powers] μ (time N T)
        (fun r μ' => r = ((codes N T).length : ℤ) ∧
          Seg μ' dst (output N T pref) ∧
          SameOutside μ μ' dst (codes N T).length) := by
  have hpowWord : ((4^W : ℕ) : ℤ) ≤ lim.word := by
    have hn : (4^W : ℕ) ≤ 4^(W+1) := Nat.pow_le_pow_right (by decide) (by omega)
    exact (show ((4^W : ℕ) : ℤ) ≤ ((4^(W+1) : ℕ) : ℤ) by exact_mod_cast hn).trans hword
  intro N
  induction N with
  | zero =>
    intro T pref dst μ hN hT hprefix hdst hpowers d hd
    have htime : 300 ≤ 300*visits 0 T := by simp [visits]
    have hdspace : dst+1 ≤ lim.space := by simpa [codes] using hdst.trans (by omega)
    have hprefZ : (pref : ℤ) ≤ lim.word := by
      exact (show (pref : ℤ) ≤ ((4^W : ℕ) : ℤ) by exact_mod_cast (show pref ≤ 4^W by omega)).trans hpowWord
    apply Meets.of_body hprog
    unfold body time
    refine Ends.iteLast (fun _ => ?_) (fun h => False.elim (by simpa using h))
    (focus
      (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
      refine Ends.storeToThen (dst) (pref : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, visits] <;> first | omega | (ring_nf; omega)) | omega | (simp [visits] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => (focus
                      try have := Std.space_le (by assumption)
                      try have := Std.const_le (by assumption)
                      simp [Limits.Addr, abs_le, -abs_mul, visits] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
    (focus
      (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
      refine Ends.setToThen (1 : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, visits] <;> first | omega | (ring_nf; omega)) | omega | (simp [visits] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => (focus
                      try have := Std.space_le (by assumption)
                      try have := Std.const_le (by assumption)
                      simp [Limits.Addr, abs_le, -abs_mul, visits] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
    refine ⟨by simp [codes],?_,?_⟩
    · simp [output_zero,seg_cons]
    · intro a ha
      simp only [codes,List.length_singleton] at ha
      change Function.update μ dst (pref : ℤ) a = _
      exact Function.update_of_ne (by omega) _ _
  | succ N ih =>
    intro T pref dst μ hN hT hprefix hdst hpowers d hd
    have hNW : N ≤ W := by omega
    have hp4Z : (0 : ℤ) ≤ ((4^N : ℕ) : ℤ) := Int.natCast_nonneg _
    have hp4Int : (0 : ℤ) ≤ (4 : ℤ)^N := by positivity
    have he : 4^(N+1)=4^N+4^N+4^N+4^N := by rw [pow_succ] <;> omega
    have hprefZ : (pref : ℤ) ≤ lim.word := by
      exact (show (pref : ℤ) ≤ ((4^W : ℕ) : ℤ) by exact_mod_cast (show pref ≤ 4^W by omega)).trans hpowWord
    have hn0le := codes_child0 N T
    have hdst0 : dst+(codes N T).length ≤ powers := by omega
    have hdst0Words : dst+(words N T).length ≤ powers := by simpa using hdst0
    have hprefix0 : pref+4^N ≤ 4^W := by omega
    have hchild0 := ih T pref dst μ hNW hT hprefix0 hdst0 hpowers (d+1) (by omega)
    have htime : 300 ≤ 300*visits (N+1) T := Nat.mul_le_mul_left 300 (visits_pos _ _)
    have hv0 := visits_child0 N T
    apply Meets.of_body hprog
    unfold body time
    refine Ends.iteLast (fun h => False.elim (by simp at h <;> omega)) (fun _ => ?_)
    (focus
      (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
      refine Ends.setToThen (N : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, visits] <;> first | omega | (ring_nf; omega)) | omega | (simp [visits] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => (focus
                      try have := Std.space_le (by assumption)
                      try have := Std.const_le (by assumption)
                      simp [Limits.Addr, abs_le, -abs_mul, visits] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
    (focus
      (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
      first | refine Ends.callToThen (hchild0 _ (by omega)) ?_ ?_ ?_ ?_ | refine Ends.callToThen (hchild0) ?_ ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, time,hv0] <;> first | omega | (ring_nf; omega)) | omega | (simp [time,hv0] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => omega
      on_goal -1 => (focus
                      try have := Std.space_le (by assumption)
                      try have := Std.const_le (by assumption)
                      simp [Limits.Addr, abs_le, -abs_mul, time,hv0] <;> omega)
      on_goal -1 => (rintro n0 μ1 ⟨hn0,hseg0,hsame0⟩ <;> try with_unfolding_none refine Ends.skip ?_))
    have hpowers1 : Powers μ1 powers (2*W) := by
      intro i hi
      rw [hsame0 (powers+i) (Or.inr (by omega))]
      exact hpowers i hi
    (focus
      (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
      refine Ends.iteIffThen ((T : ℤ) < 1705524319087108937388754) (fun hzeroZ => ?_) (fun hposZ => ?_) ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, time,hv0] <;> first | omega | (ring_nf; omega)) | omega | (simp [time,hv0] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => (focus
                      try have := Std.space_le (by assumption)
                      try have := Std.const_le (by assumption)
                      simp [Limits.Addr, abs_le, -abs_mul, time,hv0] <;> omega)
      all_goals (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_))
    · have hzero : T<1705524319087108937388754 := by omega
      (focus
        (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
        refine Ends.setToThen ((codes N T).length : ℕ) ?_ ?_ ?_
        on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, time,hn0,visits_low_succ hzero] <;> first | omega | (ring_nf; omega)) | omega | (simp [time,hn0,visits_low_succ hzero] <;> first | omega | (ring_nf; omega)))
        on_goal -1 => (focus
                        try have := Std.space_le (by assumption)
                        try have := Std.const_le (by assumption)
                        simp [Limits.Addr, abs_le, -abs_mul, time,hn0,visits_low_succ hzero] <;> omega)
        try with_unfolding_none refine Ends.skip ?_)
      refine ⟨by simpa [codes,digits_low hzero,digitCode] using hn0,?_,?_⟩
      · simpa [output_succ_low hzero] using hseg0
      · simpa [codes,digits_low hzero,digitCode] using hsame0
    · have hpos : 1705524319087108937388754 ≤ T := by omega
      have hv01 := visits_child01 hpos N
      have hn01le := codes_child01 hpos N
      have hdst1 : dst+(codes N T).length+(codes N (T-1705524319087108937388754)).length ≤ powers := by omega
      have hdst1Words : dst+(words N T).length+(words N (T-1705524319087108937388754)).length ≤ powers := by
        simpa using hdst1
      have hprefix1 : pref+4^N+4^N ≤ 4^W := by omega
      have hpowerRead := hpowers1 (2*N) (by omega)
      rw [pow_two_even] at hpowerRead
      have haddrCast : (powers : ℤ)+2*(N : ℤ) = ((powers+2*N : ℕ) : ℤ) := by
        push_cast; rfl
      have hpowerReadZ : μ1 ((powers : ℤ)+2*(N : ℤ)).toNat = ((4^N : ℕ) : ℤ) := by
        rw [haddrCast,Int.toNat_natCast,hpowerRead]
      have hargPrefix1 : (pref : ℤ)+μ1 (powers+2*N) = ((pref+4^N : ℕ) : ℤ) := by
        rw [hpowerRead]; push_cast; rfl
      have hprefixArg1 : (pref : ℤ)+μ1 (powers+2*N) ≤ lim.word := by
        rw [hargPrefix1]
        exact (show ((pref+4^N : ℕ) : ℤ) ≤ ((4^W : ℕ) : ℤ) by exact_mod_cast (show pref+4^N ≤ 4^W by omega)).trans hpowWord
      have hprefixInt1 : (pref : ℤ)+(4 : ℤ)^N ≤ lim.word := by
        simpa [hpowerRead] using hprefixArg1
      have hreadNonneg : (0 : ℤ) ≤ μ1 (powers+2*N) := by rw [hpowerRead]; positivity
      have hreadWord : μ1 (powers+2*N) ≤ lim.word := by
        rw [hpowerRead]
        exact (show ((4^N : ℕ) : ℤ) ≤ ((4^W : ℕ) : ℤ) by exact_mod_cast (Nat.pow_le_pow_right (by decide : 1 ≤ 4) hNW)).trans hpowWord
      have hchild1 := ih (T-1705524319087108937388754) (pref+4^N) (dst+(codes N T).length) μ1
        hNW (by omega) hprefix1 hdst1 hpowers1 (d+1) (by omega)
      (focus
        (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
        first | refine Ends.callToThen (hchild1 _ (by omega)) ?_ ?_ ?_ ?_ | refine Ends.callToThen (hchild1) ?_ ?_ ?_ ?_
        on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, time,hv01,hn0,hargPrefix1,hpowerRead,hpowerReadZ] <;> first | omega | (ring_nf; omega)) | omega | (simp [time,hv01,hn0,hargPrefix1,hpowerRead,hpowerReadZ] <;> first | omega | (ring_nf; omega)))
        on_goal -1 => omega
        on_goal -1 => (focus
                        try have := Std.space_le (by assumption)
                        try have := Std.const_le (by assumption)
                        simp [Limits.Addr, abs_le, -abs_mul, time,hv01,hn0,hargPrefix1,hpowerRead,hpowerReadZ] <;> omega)
        on_goal -1 => (rintro n1 μ2 ⟨hn1,hseg1,hsame1⟩ <;> try with_unfolding_none refine Ends.skip ?_))
      have hseg0' : Seg μ2 dst (output N T pref) :=
        hseg0.of_sameOutside hsame1 (Or.inl (by simp))
      have hsame01 : SameOutside μ μ2 dst
          ((codes N T).length+(codes N (T-1705524319087108937388754)).length) :=
        hsame0.then hsame1 (fun a ha => by constructor <;> omega)
      (focus
        (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
        refine Ends.iteIffThen ((T : ℤ) < 3413539902549447179746664) (fun honeZ => ?_) (fun htwoZ => ?_) ?_ ?_
        on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, time,hv01] <;> first | omega | (ring_nf; omega)) | omega | (simp [time,hv01] <;> first | omega | (ring_nf; omega)))
        on_goal -1 => (focus
                        try have := Std.space_le (by assumption)
                        try have := Std.const_le (by assumption)
                        simp [Limits.Addr, abs_le, -abs_mul, time,hv01] <;> omega)
        all_goals (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_))
      · have hone : T<3413539902549447179746664 := by omega
        have htotalBound : (((codes N T).length+(codes N (T-1705524319087108937388754)).length : ℕ) : ℤ) ≤ lim.word := by
          exact (show (((codes N T).length+(codes N (T-1705524319087108937388754)).length : ℕ) : ℤ) ≤ (lim.space : ℤ) by exact_mod_cast (show (codes N T).length+(codes N (T-1705524319087108937388754)).length ≤ lim.space by omega)).trans hw
        have htotalWords : (((words N T).length+(words N (T-1705524319087108937388754)).length : ℕ) : ℤ) ≤ lim.word := by simpa using htotalBound
        (focus
          (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
          refine Ends.setToThen ((codes N T).length+(codes N (T-1705524319087108937388754)).length : ℕ) ?_ ?_ ?_
          on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, time,hn0,hn1,visits_mid_succ hpos hone] <;> first | omega | (ring_nf; omega)) | omega | (simp [time,hn0,hn1,visits_mid_succ hpos hone] <;> first | omega | (ring_nf; omega)))
          on_goal -1 => (focus
                          try have := Std.space_le (by assumption)
                          try have := Std.const_le (by assumption)
                          simp [Limits.Addr, abs_le, -abs_mul, time,hn0,hn1,visits_mid_succ hpos hone] <;> omega)
          try with_unfolding_none refine Ends.skip ?_)
        refine ⟨?_,?_,?_⟩
        · simp [codes,digits_mid hpos hone,digitCode]
        · rw [output_succ_mid hpos hone,seg_append,output_length]
          exact ⟨hseg0',by simpa using hseg1⟩
        · simpa [codes,digits_mid hpos hone,digitCode] using hsame01
      · have htwo : 3413539902549447179746664 ≤ T := by omega
        have hcount : (codes (N+1) T).length = (codes N T).length+
            (codes N (T-1705524319087108937388754)).length+(codes N (T-3413539902549447179746664)).length := by
          simp [codes,digits_full htwo,digitCode,Nat.add_assoc]
        have hdst2 : dst+(codes N T).length+(codes N (T-1705524319087108937388754)).length+
            (codes N (T-3413539902549447179746664)).length ≤ powers := by omega
        have hdst2Words : dst+(words N T).length+(words N (T-1705524319087108937388754)).length+
            (words N (T-3413539902549447179746664)).length ≤ powers := by simpa using hdst2
        have hpowers2 : Powers μ2 powers (2*W) := by
          intro i hi
          rw [hsame1 (powers+i) (Or.inr (by omega))]
          exact hpowers1 i hi
        have hpowerRead2 := hpowers2 (2*N) (by omega)
        rw [pow_two_even] at hpowerRead2
        have hpowerRead2Z : μ2 ((powers : ℤ)+2*(N : ℤ)).toNat = ((4^N : ℕ) : ℤ) := by
          rw [haddrCast,Int.toNat_natCast,hpowerRead2]
        have hargPrefix2 : (pref : ℤ)+3*μ2 (powers+2*N) = ((pref+3*4^N : ℕ) : ℤ) := by
          rw [hpowerRead2]; push_cast; rfl
        have hprefixArg2 : (pref : ℤ)+3*μ2 (powers+2*N) ≤ lim.word := by
          rw [hargPrefix2]
          exact (show ((pref+3*4^N : ℕ) : ℤ) ≤ ((4^W : ℕ) : ℤ) by exact_mod_cast (show pref+3*4^N ≤ 4^W by omega)).trans hpowWord
        have hprefixInt2 : (pref : ℤ)+3*(4 : ℤ)^N ≤ lim.word := by
          simpa [hpowerRead2] using hprefixArg2
        have hreadNonneg2 : (0 : ℤ) ≤ μ2 (powers+2*N) := by rw [hpowerRead2]; positivity
        have hreadTripleWord : 3*μ2 (powers+2*N) ≤ lim.word := by
          rw [hpowerRead2]
          exact (show 3*((4^N : ℕ) : ℤ) ≤ ((4^W : ℕ) : ℤ) by exact_mod_cast (show 3*4^N ≤ 4^W by omega)).trans hpowWord
        have hprefix2 : pref+3*4^N+4^N ≤ 4^W := by omega
        have hchild2 := ih (T-3413539902549447179746664) (pref+3*4^N)
          (dst+(codes N T).length+(codes N (T-1705524319087108937388754)).length) μ2
          hNW (by omega) hprefix2 hdst2 hpowers2 (d+1) (by omega)
        (focus
          (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
          first | refine Ends.callToThen (hchild2 _ (by omega)) ?_ ?_ ?_ ?_ | refine Ends.callToThen (hchild2) ?_ ?_ ?_ ?_
          on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, time,visits_full_succ htwo,hn0,hn1,hargPrefix2,hpowerRead2,hpowerRead2Z] <;> first | omega | (ring_nf; omega)) | omega | (simp [time,visits_full_succ htwo,hn0,hn1,hargPrefix2,hpowerRead2,hpowerRead2Z] <;> first | omega | (ring_nf; omega)))
          on_goal -1 => omega
          on_goal -1 => (focus
                          try have := Std.space_le (by assumption)
                          try have := Std.const_le (by assumption)
                          simp [Limits.Addr, abs_le, -abs_mul, time,visits_full_succ htwo,hn0,hn1,hargPrefix2,hpowerRead2,hpowerRead2Z] <;> omega)
          on_goal -1 => (rintro n2 μ3 ⟨hn2,hseg2,hsame2⟩ <;> try with_unfolding_none refine Ends.skip ?_))
        have htotalBound : (((codes N T).length+(codes N (T-1705524319087108937388754)).length+
            (codes N (T-3413539902549447179746664)).length : ℕ) : ℤ) ≤ lim.word := by
          exact (show (((codes N T).length+(codes N (T-1705524319087108937388754)).length+
            (codes N (T-3413539902549447179746664)).length : ℕ) : ℤ) ≤ (lim.space : ℤ) by exact_mod_cast (show (codes N T).length+(codes N (T-1705524319087108937388754)).length+(codes N (T-3413539902549447179746664)).length ≤ lim.space by omega)).trans hw
        have hseg01 : Seg μ2 dst
            (output N T pref ++ output N (T-1705524319087108937388754) (pref+4^N)) := by
          rw [seg_append,output_length]
          exact ⟨hseg0',hseg1⟩
        have hseg01' : Seg μ3 dst
            (output N T pref ++ output N (T-1705524319087108937388754) (pref+4^N)) :=
          hseg01.of_sameOutside hsame2 (Or.inl (by simp [Nat.add_assoc]))
        (focus
          (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
          refine Ends.setToThen ((codes N T).length+(codes N (T-1705524319087108937388754)).length+(codes N (T-3413539902549447179746664)).length : ℕ) ?_ ?_ ?_
          on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, time,visits_full_succ htwo,hn0,hn1,hn2] <;> first | omega | (ring_nf; omega)) | omega | (simp [time,visits_full_succ htwo,hn0,hn1,hn2] <;> first | omega | (ring_nf; omega)))
          on_goal -1 => (focus
                          try have := Std.space_le (by assumption)
                          try have := Std.const_le (by assumption)
                          simp [Limits.Addr, abs_le, -abs_mul, time,visits_full_succ htwo,hn0,hn1,hn2] <;> omega)
          try with_unfolding_none refine Ends.skip ?_)
        refine ⟨by simp [hcount],?_,?_⟩
        · rw [output_succ_full htwo,seg_append,List.length_append,output_length,output_length]
          exact ⟨hseg01',by simpa [Nat.add_assoc] using hseg2⟩
        · rw [hcount]
          exact hsame01.then hsame2 (fun a ha => by constructor <;> omega)

def program : Program := [body 0]

theorem program_meets {W powers N T pref dst d : ℕ} {μ : ℕ → ℤ}
    (hw : (lim.space : ℤ) ≤ lim.word)
    (hspace : powers+(2*W+1) ≤ lim.space)
    (hword : ((4^(W+1) : ℕ) : ℤ) ≤ lim.word)
    (hcontrol : ((3413539902549447179746664*W+3413539902549447179746924 : ℕ) : ℤ) ≤ lim.word)
    (hN : N ≤ W) (hT : T ≤ 3413539902549447179746664*W) (hprefix : pref+4^N ≤ 4^W)
    (hdst : dst+(codes N T).length ≤ powers) (hpowers : Powers μ powers (2*W))
    (hd : d+N ≤ lim.depth) :
    Meets lim program 0 d [N,T,pref,dst,powers] μ (time N T)
      (fun r μ' => r = ((codes N T).length : ℤ) ∧
        Seg μ' dst (output N T pref) ∧ SameOutside μ μ' dst (codes N T).length) :=
  meets rfl hw hspace hword hcontrol N T pref dst μ hN hT hprefix hdst hpowers d hd

end ThreeSum.LightCacheEnumeration
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/


