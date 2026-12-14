-- Prove2me | Definitions.hex_3e.hex_ef.Def_WSubmissionWeightedLightNearEnumeration
-- name    : WSubmissionWeightedLightNearEnumeration
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-14T08:34:02.895635+00:00
-- url     : https://prove2.me/theorems/3eefe82c-94eb-5a0a-b37b-fcc5f1ccd1ad
-- title:
--   W module Submission.Weighted.LightNearEnumeration
-- statement:
--   Deterministic integer 3SUM in O(n^1.9202794081847461) word-RAM time: a single word-RAM program decides 3SUM on every instance, and for every kappa its running time is O(n^r) with r = 19202794081847461/10^16 on inputs of polynomial magnitude, for all sufficiently large word sizes. The internal threshold is 1920279408184742288378697551909589122/10^36, strictly below the stated rational. mvp593/math 3sum.
-- source:
--   mvp593/math 3sum/publish (Apache-2.0; Wang Jiong-han weighted cache, c0ldzy17/floration ternary construction, Wharton/Bojnal; benchmark Alman-Vassilevska Williams via Anthropic). Lean v4.33.1 native. Internal exponent 1920279408184742288378697551909589122/10^36; mission specialization at 19202794081847461/10^16 by norm_num.

import Definitions.hex_d9.hex_30.Def_WSubmissionThreeSumLightTernaryEnumeration
import Definitions.hex_3e.hex_d2.Def_WSubmissionWeightedNearEnumeration
import Definitions.hex_6a.hex_7b.Def_WSubmissionThreeSumApspLangRegions
import Definitions.hex_53.hex_1b.Def_WSubmissionThreeSumLightSubsetAddress
import Definitions.hex_4e.hex_af.Def_WSubmissionWeightedAddresses
import Definitions.hex_da.hex_1a.Def_WSubmissionWeightedEnumeration
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
/-
Adapted from c0ldzy17/Joshua Wharton, proof-factory/3sum-bound,
commit 8af82141280754b0c46d3dacb926426265da6f99. Apache-2.0.
Local change: cache digit costs (0,1705524319087108937388754,3413539902549447179746664); ordinary algebraic rank unchanged.
-/

/-! # Actual guarded branches for a pruned ternary query neighborhood -/

namespace ThreeSum.LightWeightedNearEnumeration

open Light ThreeSum.LightSubsetAddress ThreeSum.WeightedAddresses
open ThreeSum.WeightedEnumeration (digitCost)
open ThreeSum.WeightedNearEnumeration

set_option maxHeartbeats 8000000
set_option maxRecDepth 24000
attribute [local irreducible] Nat.sub Nat.add Nat.mul


def output (qs : List ℕ) (D pref : ℕ) : List ℤ :=
  (words qs D).map (fun rs => ((pref+code rs : ℕ) : ℤ))

def Allowed (q r D : ℕ) : Prop := digitCost r ≤ digitCost q ∧ digitCost q-digitCost r ≤ D

instance (q r D : ℕ) : Decidable (Allowed q r D) := inferInstanceAs (Decidable (_ ∧ _))

def branchOutput (qs : List ℕ) (D pref q r : ℕ) : List ℤ :=
  if Allowed q r D then output qs (D-(digitCost q-digitCost r)) (pref+digitCode r*4^qs.length) else []

def branchCount (qs : List ℕ) (D q r : ℕ) : ℕ :=
  if Allowed q r D then (words qs (D-(digitCost q-digitCost r))).length else 0

def branchVisits (qs : List ℕ) (D q r : ℕ) : ℕ :=
  if Allowed q r D then visits qs (D-(digitCost q-digitCost r)) else 0

@[simp] theorem output_length (qs : List ℕ) (D pref : ℕ) :
    (output qs D pref).length = (words qs D).length := by simp [output]

@[simp] theorem branchOutput_length (qs : List ℕ) (D pref q r : ℕ) :
    (branchOutput qs D pref q r).length = branchCount qs D q r := by
  unfold branchOutput branchCount
  split_ifs <;> simp

theorem map_cons_output (qs : List ℕ) (D pref r : ℕ) :
    (words qs D).map (fun rs => ((pref+code (r::rs) : ℕ) : ℤ)) =
      output qs D (pref+digitCode r*4^qs.length) := by
  unfold output
  apply List.map_congr_left
  intro rs hrs
  have hlen := admitted_length ((mem_words qs rs D).mp hrs)
  simp [code,hlen,Nat.add_assoc]

theorem output_cons (q : Fin 3) (qs : List ℕ) (D pref : ℕ) :
    output (q.val::qs) D pref = branchOutput qs D pref q.val 0 ++
      branchOutput qs D pref q.val 1 ++ branchOutput qs D pref q.val 2 := by
  have hg : output (q.val::qs) D pref = (digits q.val D).flatMap
      (fun r => output qs (D-(digitCost q.val-digitCost r)) (pref+digitCode r*4^qs.length)) := by
    unfold output
    rw [words,List.map_flatMap]
    apply List.flatMap_congr
    intro r hr
    rw [List.map_map]
    exact map_cons_output qs (D-(digitCost q.val-digitCost r)) pref r
  rw [hg]
  fin_cases q <;> by_cases h512 : 1705524319087108937388754≤D <;> by_cases h513 : 1708015583462338242357910≤D <;> by_cases h1025 : 3413539902549447179746664≤D <;>
    simp_all [digits,List.range_succ,branchOutput,Allowed,digitCode,digitCost,List.append_assoc] <;>
      split_ifs <;> (try simp_all) <;> omega

theorem visits_cons (q : Fin 3) (qs : List ℕ) (D : ℕ) :
    visits (q.val::qs) D = 1+branchVisits qs D q.val 0+
      branchVisits qs D q.val 1+branchVisits qs D q.val 2 := by
  fin_cases q <;> by_cases h512 : 1705524319087108937388754≤D <;> by_cases h513 : 1708015583462338242357910≤D <;> by_cases h1025 : 3413539902549447179746664≤D <;>
    simp_all [visits,digits,List.range_succ,branchVisits,Allowed,digitCost,Nat.add_assoc] <;>
      split_ifs <;> (try simp_all) <;> omega

/-- Branch arguments: tail width, deficit budget, prefix, output base,
powers base, tail cap base, head cap, requested lower digit. -/
def branchBody (pSelf : ℕ) : Stmt :=
  .ite (v 7 ≤' v 6)
    (.ite (v 6 -' v 7 ≤' v 1)
      (.ite (v 7 =' k 3413539902549447179746664) (.set 8 (k 3))
        (.ite (v 7 =' k 1705524319087108937388754) (.set 8 (k 1)) (.set 8 (k 0))) ;;
        .call pSelf [v 0,v 1 -' (v 6 -' v 7),
          v 2 +' v 8 *' M (v 4 +' k 2 *' v 0),v 3,v 4,v 5] 0)
      (.set 0 (k 0)))
    (.set 0 (k 0))

/-- Main arguments: width, deficit budget, prefix, output base, powers base,
cap-word base. Each cap is read from actual memory once. -/
def body (pBranch : ℕ) : Stmt :=
  .ite (v 0 <' k 1)
    (.store (v 3) (v 2) ;; .set 0 (k 1))
    (.set 6 (v 0 -' k 1) ;;
      .set 7 (M (v 5)) ;;
      .call pBranch [v 6,v 1,v 2,v 3,v 4,v 5 +' k 1,v 7,k 0] 8 ;;
      .call pBranch [v 6,v 1,v 2,v 3 +' v 8,v 4,v 5 +' k 1,v 7,k 1705524319087108937388754] 9 ;;
      .call pBranch [v 6,v 1,v 2,v 3 +' v 8 +' v 9,v 4,v 5 +' k 1,v 7,k 3413539902549447179746664] 10 ;;
      .set 0 (v 8 +' v 9 +' v 10))

def time (qs : List ℕ) (D : ℕ) : ℕ := 900 * visits qs D

def branchTime (qs : List ℕ) (D q r : ℕ) : ℕ := 900 * branchVisits qs D q r + 200

variable {lim : Limits} {P : Program}

theorem branch_meets {pBranch pSelf W N D pref dst powers caps d : ℕ}
    (hprog : P[pBranch]? = some (branchBody pSelf)) (qs : List ℕ) (q r : Fin 3)
    (μ : ℕ → ℤ) (hw : (lim.space : ℤ) ≤ lim.word)
    (hspace : powers+(2*W+1) ≤ lim.space)
    (hword : ((4^(W+1) : ℕ) : ℤ) ≤ lim.word)
    (hcontrol : ((3413539902549447179746664*W+3413539902549447179746924 : ℕ) : ℤ) ≤ lim.word)
    (hpowers : Powers μ powers (2*W)) (hN : N ≤ W) (hlen : qs.length = N)
    (hDmax : D ≤ 3413539902549447179746664*W) (hdst : dst ≤ lim.space) (hcaps : caps ≤ lim.space)
    (hpref : pref+digitCode r.val*4^N+4^N ≤ 4^W)
    (hChild : Allowed q.val r.val D →
      Meets lim P pSelf (d+1)
        [N,D-(digitCost q.val-digitCost r.val),pref+digitCode r.val*4^N,dst,powers,caps] μ
        (time qs (D-(digitCost q.val-digitCost r.val)))
        (fun count μ' => count = ((words qs (D-(digitCost q.val-digitCost r.val))).length : ℤ) ∧
          Seg μ' dst (output qs (D-(digitCost q.val-digitCost r.val)) (pref+digitCode r.val*4^N)) ∧
          SameOutside μ μ' dst (words qs (D-(digitCost q.val-digitCost r.val))).length))
    (hd : d+1 ≤ lim.depth) :
    Meets lim P pBranch d [N,D,pref,dst,powers,caps,digitCost q.val,digitCost r.val] μ
      (branchTime qs D q.val r.val)
      (fun count μ' => count = (branchCount qs D q.val r.val : ℤ) ∧
        Seg μ' dst (branchOutput qs D pref q.val r.val) ∧
        SameOutside μ μ' dst (branchCount qs D q.val r.val)) := by
  have hpow := hpowers (2*N) (by omega)
  rw [ThreeSum.LightTernaryEnumeration.pow_two_even] at hpow
  have haddr : ((powers : ℤ)+2*(N : ℤ)).toNat = powers+2*N := by
    rw [show (2 : ℤ)*(N : ℤ) = ((2*N : ℕ) : ℤ) by push_cast; rfl,
      ← Nat.cast_add,Int.toNat_natCast]
  have hpowerNonneg : (0 : ℤ) ≤ μ (powers+2*N) := by rw [hpow]; positivity
  have hpowWord : ((4^W : ℕ) : ℤ) ≤ lim.word :=
    (show ((4^W : ℕ) : ℤ) ≤ ((4^(W+1) : ℕ) : ℤ) by
      exact_mod_cast Nat.pow_le_pow_right (by decide : 1 ≤ 4) (Nat.le_succ W)).trans hword
  have htritWord : 3 ≤ lim.word := by
    have h4 : 4^1 ≤ 4^(W+1) := Nat.pow_le_pow_right (by decide) (by omega)
    have hh : (4 : ℤ) ≤ ((4^(W+1) : ℕ) : ℤ) := by exact_mod_cast h4
    omega
  have hpowerWord : μ (powers+2*N) ≤ lim.word := by
    rw [hpow]
    exact (show ((4^N : ℕ) : ℤ) ≤ ((4^W : ℕ) : ℤ) by
      exact_mod_cast Nat.pow_le_pow_right (by decide : 1 ≤ 4) hN).trans hpowWord
  have harg : (pref : ℤ)+(digitCode r.val : ℤ)*μ (powers+2*N) =
      ((pref+digitCode r.val*4^N : ℕ) : ℤ) := by rw [hpow]; push_cast; rfl
  have hargWord : ((pref+digitCode r.val*4^N : ℕ) : ℤ) ≤ lim.word :=
    (show ((pref+digitCode r.val*4^N : ℕ) : ℤ) ≤ ((4^W : ℕ) : ℤ) by
      exact_mod_cast (show pref+digitCode r.val*4^N ≤ 4^W by omega)).trans hpowWord
  have hprodWord : (digitCode r.val : ℤ)*μ (powers+2*N) ≤ lim.word := by
    rw [hpow]
    exact (show (digitCode r.val : ℤ)*((4^N : ℕ) : ℤ) ≤ ((4^W : ℕ) : ℤ) by
      exact_mod_cast (show digitCode r.val*4^N ≤ 4^W by omega)).trans hpowWord
  have hprodNonneg : 0 ≤ (digitCode r.val : ℤ)*μ (powers+2*N) := by positivity
  have hqcost : digitCost q.val≤3413539902549447179746664 := by fin_cases q <;> norm_num [digitCost]
  have hrcost : digitCost r.val≤3413539902549447179746664 := by fin_cases r <;> norm_num [digitCost]
  apply Meets.of_body hprog
  unfold branchBody branchTime
  (focus
    (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
    refine Ends.iteIffThen ((digitCost r.val : ℤ) ≤ (digitCost q.val : ℤ)) (fun hle => ?_) (fun hnle => ?_) ?_ ?_
    on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, branchVisits,time] <;> first | omega | (ring_nf; omega)) | omega | (simp [branchVisits,time] <;> first | omega | (ring_nf; omega)))
    on_goal -1 => (focus
                    try have := Std.space_le (by assumption)
                    try have := Std.const_le (by assumption)
                    simp [Limits.Addr, abs_le, -abs_mul, branchVisits,time] <;> omega)
    all_goals (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_))
  · have hrq : digitCost r.val ≤ digitCost q.val := by exact_mod_cast hle
    (focus
      (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
      refine Ends.iteIffThen ((digitCost q.val : ℤ)-(digitCost r.val : ℤ) ≤ (D : ℤ)) (fun hD => ?_) (fun hnD => ?_) ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, branchVisits,time] <;> first | omega | (ring_nf; omega)) | omega | (simp [branchVisits,time] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => (focus
                      try have := Std.space_le (by assumption)
                      try have := Std.const_le (by assumption)
                      simp [Limits.Addr, abs_le, -abs_mul, branchVisits,time] <;> omega)
      all_goals (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_))
    · have hallow : Allowed q.val r.val D := by unfold Allowed; omega
      have hbudget : (D : ℤ)-((digitCost q.val : ℤ)-(digitCost r.val : ℤ)) =
          ((D-(digitCost q.val-digitCost r.val) : ℕ) : ℤ) := by omega
      have hc := hChild hallow
      have hbranch : branchVisits qs D q.val r.val = visits qs (D-(digitCost q.val-digitCost r.val)) := by
        simp [branchVisits,hallow]
      fin_cases r
      all_goals norm_num [digitCode] at harg hargWord hprodWord hprodNonneg hc hpref hbranch hbudget hallow
      · (focus
          (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
          refine Ends.iteIffThen ((0 : ℤ)=3413539902549447179746664) (fun he => ?_) (fun hne => ?_) ?_ ?_
          on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hbranch,time] <;> first | omega | (ring_nf; omega)) | omega | (simp [hbranch,time] <;> first | omega | (ring_nf; omega)))
          on_goal -1 => (focus
                          try have := Std.space_le (by assumption)
                          try have := Std.const_le (by assumption)
                          simp [Limits.Addr, abs_le, -abs_mul, hbranch,time] <;> omega)
          all_goals (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_))
        · exfalso; norm_num at he
        · (focus
            (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
            refine Ends.iteIffThen ((0 : ℤ)=1705524319087108937388754) (fun he1 => ?_) (fun hn1 => ?_) ?_ ?_
            on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hbranch,time] <;> first | omega | (ring_nf; omega)) | omega | (simp [hbranch,time] <;> first | omega | (ring_nf; omega)))
            on_goal -1 => (focus
                            try have := Std.space_le (by assumption)
                            try have := Std.const_le (by assumption)
                            simp [Limits.Addr, abs_le, -abs_mul, hbranch,time] <;> omega)
            all_goals (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_))
          · exfalso; norm_num at he1
          · (focus
            (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
            refine Ends.setToThen (0 : ℕ) ?_ ?_ ?_
            on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hbranch,time] <;> first | omega | (ring_nf; omega)) | omega | (simp [hbranch,time] <;> first | omega | (ring_nf; omega)))
            on_goal -1 => (focus
                            try have := Std.space_le (by assumption)
                            try have := Std.const_le (by assumption)
                            simp [Limits.Addr, abs_le, -abs_mul, hbranch,time] <;> omega)
            try with_unfolding_none refine Ends.skip ?_)
            (focus
              (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
              first | refine Ends.callToThen (hc _ (by omega)) ?_ ?_ ?_ ?_ | refine Ends.callToThen (hc) ?_ ?_ ?_ ?_
              on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hbranch,time,hbudget,haddr,hpow,harg] <;> first | omega | (ring_nf; omega)) | omega | (simp [hbranch,time,hbudget,haddr,hpow,harg] <;> first | omega | (ring_nf; omega)))
              on_goal -1 => omega
              on_goal -1 => (focus
                              try have := Std.space_le (by assumption)
                              try have := Std.const_le (by assumption)
                              simp [Limits.Addr, abs_le, -abs_mul, hbranch,time,hbudget,haddr,hpow,harg] <;> omega)
              on_goal -1 => (rintro count μ' ⟨hr,hseg,hkeep⟩ <;> try with_unfolding_none refine Ends.skip ?_))
            exact ⟨by simpa [branchCount,hallow] using hr,
              by simpa [branchOutput,hallow,hlen,digitCode] using hseg,
              by simpa [branchCount,hallow] using hkeep⟩
      · (focus
          (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
          refine Ends.iteIffThen ((1705524319087108937388754 : ℤ)=3413539902549447179746664) (fun he => ?_) (fun hne => ?_) ?_ ?_
          on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hbranch,time] <;> first | omega | (ring_nf; omega)) | omega | (simp [hbranch,time] <;> first | omega | (ring_nf; omega)))
          on_goal -1 => (focus
                          try have := Std.space_le (by assumption)
                          try have := Std.const_le (by assumption)
                          simp [Limits.Addr, abs_le, -abs_mul, hbranch,time] <;> omega)
          all_goals (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_))
        · exfalso; norm_num at he
        · (focus
            (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
            refine Ends.iteIffThen ((1705524319087108937388754 : ℤ)=1705524319087108937388754) (fun he1 => ?_) (fun hn1 => ?_) ?_ ?_
            on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hbranch,time] <;> first | omega | (ring_nf; omega)) | omega | (simp [hbranch,time] <;> first | omega | (ring_nf; omega)))
            on_goal -1 => (focus
                            try have := Std.space_le (by assumption)
                            try have := Std.const_le (by assumption)
                            simp [Limits.Addr, abs_le, -abs_mul, hbranch,time] <;> omega)
            all_goals (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_))
          · (focus
            (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
            refine Ends.setToThen (1 : ℕ) ?_ ?_ ?_
            on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hbranch,time] <;> first | omega | (ring_nf; omega)) | omega | (simp [hbranch,time] <;> first | omega | (ring_nf; omega)))
            on_goal -1 => (focus
                            try have := Std.space_le (by assumption)
                            try have := Std.const_le (by assumption)
                            simp [Limits.Addr, abs_le, -abs_mul, hbranch,time] <;> omega)
            try with_unfolding_none refine Ends.skip ?_)
            (focus
              (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
              first | refine Ends.callToThen (hc _ (by omega)) ?_ ?_ ?_ ?_ | refine Ends.callToThen (hc) ?_ ?_ ?_ ?_
              on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hbranch,time,hbudget,haddr,hpow,harg] <;> first | omega | (ring_nf; omega)) | omega | (simp [hbranch,time,hbudget,haddr,hpow,harg] <;> first | omega | (ring_nf; omega)))
              on_goal -1 => omega
              on_goal -1 => (focus
                              try have := Std.space_le (by assumption)
                              try have := Std.const_le (by assumption)
                              simp [Limits.Addr, abs_le, -abs_mul, hbranch,time,hbudget,haddr,hpow,harg] <;> omega)
              on_goal -1 => (rintro count μ' ⟨hr,hseg,hkeep⟩ <;> try with_unfolding_none refine Ends.skip ?_))
            exact ⟨by simpa [branchCount,hallow] using hr,
              by simpa [branchOutput,hallow,hlen,digitCode] using hseg,
              by simpa [branchCount,hallow] using hkeep⟩
          · exfalso; exact hn1 rfl
      · (focus
          (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
          refine Ends.iteIffThen ((3413539902549447179746664 : ℤ)=3413539902549447179746664) (fun he => ?_) (fun hne => ?_) ?_ ?_
          on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hbranch,time] <;> first | omega | (ring_nf; omega)) | omega | (simp [hbranch,time] <;> first | omega | (ring_nf; omega)))
          on_goal -1 => (focus
                          try have := Std.space_le (by assumption)
                          try have := Std.const_le (by assumption)
                          simp [Limits.Addr, abs_le, -abs_mul, hbranch,time] <;> omega)
          all_goals (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_))
        · (focus
          (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
          refine Ends.setToThen (3 : ℕ) ?_ ?_ ?_
          on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hbranch,time] <;> first | omega | (ring_nf; omega)) | omega | (simp [hbranch,time] <;> first | omega | (ring_nf; omega)))
          on_goal -1 => (focus
                          try have := Std.space_le (by assumption)
                          try have := Std.const_le (by assumption)
                          simp [Limits.Addr, abs_le, -abs_mul, hbranch,time] <;> omega)
          try with_unfolding_none refine Ends.skip ?_)
          (focus
            (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
            first | refine Ends.callToThen (hc _ (by omega)) ?_ ?_ ?_ ?_ | refine Ends.callToThen (hc) ?_ ?_ ?_ ?_
            on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hbranch,time,hbudget,haddr,hpow,harg] <;> first | omega | (ring_nf; omega)) | omega | (simp [hbranch,time,hbudget,haddr,hpow,harg] <;> first | omega | (ring_nf; omega)))
            on_goal -1 => omega
            on_goal -1 => (focus
                            try have := Std.space_le (by assumption)
                            try have := Std.const_le (by assumption)
                            simp [Limits.Addr, abs_le, -abs_mul, hbranch,time,hbudget,haddr,hpow,harg] <;> omega)
            on_goal -1 => (rintro count μ' ⟨hr,hseg,hkeep⟩ <;> try with_unfolding_none refine Ends.skip ?_))
          exact ⟨by simpa [branchCount,hallow] using hr,
            by simpa [branchOutput,hallow,hlen,digitCode] using hseg,
            by simpa [branchCount,hallow] using hkeep⟩
        · exfalso; exact hne rfl
    · have hallow : ¬ Allowed q.val r.val D := by unfold Allowed; omega
      (focus
        (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
        refine Ends.setToThen (0) ?_ ?_ ?_
        on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, branchVisits,hallow,time] <;> first | omega | (ring_nf; omega)) | omega | (simp [branchVisits,hallow,time] <;> first | omega | (ring_nf; omega)))
        on_goal -1 => (focus
                        try have := Std.space_le (by assumption)
                        try have := Std.const_le (by assumption)
                        simp [Limits.Addr, abs_le, -abs_mul, branchVisits,hallow,time] <;> omega)
        try with_unfolding_none refine Ends.skip ?_)
      exact ⟨by simp [branchCount,hallow],by simp [branchOutput,hallow,Seg],SameOn.refl⟩
  · have hallow : ¬ Allowed q.val r.val D := by unfold Allowed; omega
    (focus
      (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
      refine Ends.setToThen (0) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, branchVisits,hallow,time] <;> first | omega | (ring_nf; omega)) | omega | (simp [branchVisits,hallow,time] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => (focus
                      try have := Std.space_le (by assumption)
                      try have := Std.const_le (by assumption)
                      simp [Limits.Addr, abs_le, -abs_mul, branchVisits,hallow,time] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
    exact ⟨by simp [branchCount,hallow],by simp [branchOutput,hallow,Seg],SameOn.refl⟩

def program : Program := [body 1,branchBody 0]

theorem time_bound (qs : List ℕ) (D : ℕ) :
    time qs D ≤ 900*((qs.length+1)*(words qs D).length) :=
  Nat.mul_le_mul_left 900 (visits_le qs D)

end ThreeSum.LightWeightedNearEnumeration
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/


