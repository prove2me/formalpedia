-- Prove2me | Definitions.hex_48.hex_8a.Def_WSubmissionThreeSumLightPairSearch
-- name    : WSubmissionThreeSumLightPairSearch
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-14T12:19:34.262734+00:00
-- url     : https://prove2.me/theorems/488a886b-401b-5106-a01a-602c45b2c11d
-- title:
--   W module Submission.ThreeSum.LightPairSearch
-- statement:
--   Deterministic integer 3SUM in O(n^1.9202794081847461) word-RAM time: a single word-RAM program decides 3SUM on every instance, and for every kappa its running time is O(n^r) with r = 19202794081847461/10^16 on inputs of polynomial magnitude, for all sufficiently large word sizes. The internal threshold is 1920279408184742288378697551909589122/10^36, strictly below the stated rational. mvp593/math 3sum.
-- source:
--   mvp593/math 3sum/publish (Apache-2.0; Wang Jiong-han weighted cache, c0ldzy17/floration ternary construction, Wharton/Bojnal; benchmark Alman-Vassilevska Williams via Anthropic). Lean v4.33.1 native. Internal exponent 1920279408184742288378697551909589122/10^36; mission specialization at 19202794081847461/10^16 by norm_num.

import Definitions.hex_fe.hex_42.Def_WSubmissionThreeSumLightArray
import Definitions.hex_6d.hex_8d.Def_WSubmissionThreeSumPairFirst
import Definitions.hex_ba.hex_ac.Def_WSubmissionThreeSumApspLangTactics
import Definitions.hex_6a.hex_7b.Def_WSubmissionThreeSumApspLangRegions
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

namespace ThreeSum.LightPairSearch
open Light
set_option maxHeartbeats 300000
set_option maxRecDepth 18000

def rowBody (pPred : ℕ) : Stmt :=
  .for 4 (v 0)
    (.ite (v 3 =' k 0)
      (.call pPred [v 1,v 4,v 2] 5 ;;
        .ite (k 0 <' v 5) (.set 3 (k 1 +' v 1 *' v 0 +' v 4)) .skip)
      .skip) ;;
  .set 0 (v 3)

def rowTime (q T : ℕ) : ℕ := q*(T+100)+20

def RowInv (I : (ℕ → ℤ) → Prop) (q u ctx : ℕ)
    (good : ℕ → ℕ → Prop) [DecidableRel good] (j : ℕ) (σ : State) : Prop :=
  ∃ (r : ℤ) (ν : ℕ → ℤ),
    σ=⟨frame [q,u,ctx,first (goodCode q good) (u*q+j),j,r],ν⟩ ∧ I ν

variable {lim : Limits} {P : Program}

theorem row_meets {pRow pPred q u ctx T d : ℕ}
    (hrow : P[pRow]?=some (rowBody pPred))
    (good : ℕ → ℕ → Prop) [DecidableRel good] (I : (ℕ → ℤ) → Prop)
    (hq : 0<q) (hu : u<q) (μ : ℕ → ℤ) (hI : I μ)
    (hword : ((q*q+q+ctx+20 : ℕ) : ℤ) ≤ lim.word)
    (hd : d<lim.depth)
    (hpred : ∀ v<q, ∀ ν, I ν → Meets lim P pPred (d+1) [u,v,ctx] ν T
      (fun r ξ => r=(if good u v then 1 else 0) ∧ I ξ)) :
    Meets lim P pRow d [q,u,ctx,first (goodCode q good) (u*q)] μ (rowTime q T)
      (fun r ν => r=(first (goodCode q good) ((u+1)*q) : ℤ) ∧ I ν) := by
  have hqW : (q : ℤ) ≤ lim.word := by omega
  have huW : (u : ℤ) ≤ lim.word := by omega
  have hctxW : (ctx : ℤ) ≤ lim.word := by omega
  have hcode (j : ℕ) (hj : j≤q) : u*q+j≤q*q := by
    have hh := Nat.mul_le_mul_right q (show u+1≤q by omega)
    nlinarith
  apply Meets.of_body hrow
  unfold rowBody rowTime
  refine Ends.pieceThen (Ends.for (T := q*(T+100)+10)
    (Q := RowInv I q u ctx good q) (RowInv I q u ctx good) q (T+80)
    ?_ ?_ ?_ ?_ (hT := by (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] <;> first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega))))) ?_ (hT := by (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] <;> first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega))))
  · refine ⟨0,μ,?_,hI⟩
    simp only [Nat.add_zero,update_frame_setLocal]
    exact congrArg (fun loc => (⟨loc,μ⟩ : State)) (frame_append_zeros _ 1).symm
  · rintro j _ hj _ ⟨rval,ν,rfl,hν⟩
    have hprefix := first_le (goodCode q good) (u*q+j)
    have hprefixNext := first_le (goodCode q good) (u*q+(j+1))
    have hjW : (j : ℤ) ≤ lim.word := by omega
    have hsmall := hcode j (by omega)
    have hsmallNext := hcode (j+1) (by omega)
    have hprod : ((u*q : ℕ) : ℤ) ≤ lim.word := by omega
    have hcodeW : ((u*q+j+1 : ℕ) : ℤ) ≤ lim.word := by omega
    have hprefW : ((first (goodCode q good) (u*q+j) : ℕ) : ℤ) ≤ lim.word := by omega
    have hgood := goodCode_pair q u j hq hj good
    (focus
      (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
      refine Ends.iteIffThen (first (goodCode q good) (u*q+j)=0) (fun hz => ?_) (fun hnz => ?_) ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] <;> first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => (focus
                      try have := Std.space_le (by assumption)
                      try have := Std.const_le (by assumption)
                      simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
      all_goals (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_))
    · (focus
      (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
      first | refine Ends.callToThen (hpred j hj ν hν _ (by omega)) ?_ ?_ ?_ ?_ | refine Ends.callToThen (hpred j hj ν hν) ?_ ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] <;> first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => omega
      on_goal -1 => (focus
                      try have := Std.space_le (by assumption)
                      try have := Std.const_le (by assumption)
                      simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
      on_goal -1 => (rintro result ξ ⟨hr,hξ⟩ <;> try with_unfolding_none refine Ends.skip ?_))
      by_cases hg : good u j
      · have hr' : result=1 := by simpa only [hg,ite_true] using hr
        (focus
          (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
          refine Ends.iteIffThen ((0 : ℤ)<result) (fun hpos => ?_) (fun hnonpos => ?_) ?_ ?_
          on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hr'] <;> first | omega | (ring_nf; omega)) | omega | (simp [hr'] <;> first | omega | (ring_nf; omega)))
          on_goal -1 => (focus
                          try have := Std.space_le (by assumption)
                          try have := Std.const_le (by assumption)
                          simp [Limits.Addr, abs_le, -abs_mul, hr'] <;> omega)
          all_goals (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_))
        · (focus
          (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
          refine Ends.setToThen (u*q+j+1 : ℕ) ?_ ?_ ?_
          on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_assoc] <;> first | omega | (ring_nf; omega)) | omega | (simp [Nat.add_assoc] <;> first | omega | (ring_nf; omega)))
          on_goal -1 => (focus
                          try have := Std.space_le (by assumption)
                          try have := Std.const_le (by assumption)
                          simp [Limits.Addr, abs_le, -abs_mul, Nat.add_assoc] <;> omega)
          try with_unfolding_none refine Ends.skip ?_)
          refine ⟨by simp,1,ξ,?_,hξ⟩
          have hgc := hgood.mpr hg
          simp [first,hz,hgc,update_frame_setLocal,Nat.add_assoc,hr']
        · omega
      · have hr' : result=0 := by simpa only [hg,ite_false] using hr
        (focus
          (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
          refine Ends.iteIffThen ((0 : ℤ)<result) (fun hpos => ?_) (fun hnonpos => ?_) ?_ ?_
          on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hr'] <;> first | omega | (ring_nf; omega)) | omega | (simp [hr'] <;> first | omega | (ring_nf; omega)))
          on_goal -1 => (focus
                          try have := Std.space_le (by assumption)
                          try have := Std.const_le (by assumption)
                          simp [Limits.Addr, abs_le, -abs_mul, hr'] <;> omega)
          all_goals (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_))
        · omega
        · apply Ends.skip
          refine ⟨by simp,0,ξ,?_,hξ⟩
          have hgc : ¬goodCode q good (u*q+j) := by simpa only [hgood] using hg
          simp [first,hz,hgc,update_frame_setLocal,Nat.add_assoc,hr']
    · apply Ends.skip
      refine ⟨by simp,rval,ν,?_,hν⟩
      simp [first,hnz,update_frame_setLocal,Nat.add_assoc]
  · intro σ _ hshape; exact hshape
  · rintro j _ hj _ ⟨rval,ν,rfl,hν⟩; simp
  · rintro σ ⟨rval,ν,rfl,hν⟩
    have hb := first_le (goodCode q good) (u*q+q)
    have hsmall := hcode q le_rfl
    (focus
      (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
      refine Ends.setToThen (first (goodCode q good) ((u+1)*q) : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_mul,Nat.one_mul] <;> first | omega | (ring_nf; omega)) | omega | (simp [Nat.add_mul,Nat.one_mul] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => (focus
                      try have := Std.space_le (by assumption)
                      try have := Std.const_le (by assumption)
                      simp [Limits.Addr, abs_le, -abs_mul, Nat.add_mul,Nat.one_mul] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
    exact ⟨rfl,hν⟩

end ThreeSum.LightPairSearch
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/


