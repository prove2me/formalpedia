-- Prove2me | Definitions.hex_21.hex_5c.Def_WSubmissionThreeSumLightOriginalBucketFilter
-- name    : WSubmissionThreeSumLightOriginalBucketFilter
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-14T12:30:32.856483+00:00
-- url     : https://prove2.me/theorems/215c58c8-da05-57c7-a8f2-9711506d2b7c
-- title:
--   W module Submission.ThreeSum.LightOriginalBucketFilter
-- statement:
--   Deterministic integer 3SUM in O(n^1.9202794081847461) word-RAM time: a single word-RAM program decides 3SUM on every instance, and for every kappa its running time is O(n^r) with r = 19202794081847461/10^16 on inputs of polynomial magnitude, for all sufficiently large word sizes. The internal threshold is 1920279408184742288378697551909589122/10^36, strictly below the stated rational. mvp593/math 3sum.
-- source:
--   mvp593/math 3sum/publish (Apache-2.0; Wang Jiong-han weighted cache, c0ldzy17/floration ternary construction, Wharton/Bojnal; benchmark Alman-Vassilevska Williams via Anthropic). Lean v4.33.1 native. Internal exponent 1920279408184742288378697551909589122/10^36; mission specialization at 19202794081847461/10^16 by norm_num.

import Definitions.hex_7a.hex_46.Def_WSubmissionThreeSumLightHistogram
import Definitions.hex_ba.hex_ac.Def_WSubmissionThreeSumApspLangTactics
import Definitions.hex_6a.hex_7b.Def_WSubmissionThreeSumApspLangRegions
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

/-! Actual filtering of original record indices by physical hash-bucket size. -/
noncomputable section
namespace ThreeSum.LightOriginalBucketFilter
open Light
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 4000000
set_option maxRecDepth 10000

def good (keys counts : ℕ → ℕ) (n : ℕ) : List ℕ := (List.range n).filter fun i => counts (keys i)=1
def bad (keys counts : ℕ → ℕ) (n : ℕ) : List ℕ := (List.range n).filter fun i => counts (keys i)≠1

def cells (xs : List ℕ) : List ℤ := xs.map (fun i => (i : ℤ))

@[simp] theorem good_zero (keys counts : ℕ → ℕ) : good keys counts 0=[] := rfl
@[simp] theorem bad_zero (keys counts : ℕ → ℕ) : bad keys counts 0=[] := rfl

theorem lengths (keys counts : ℕ → ℕ) (n : ℕ) :
    (good keys counts n).length≤n ∧ (bad keys counts n).length≤n := by
  constructor <;> apply (List.length_filter_le _ _).trans_eq (List.length_range : (List.range n).length=n)

theorem good_succ (keys counts : ℕ → ℕ) (n : ℕ) :
    good keys counts (n+1)=good keys counts n++if counts (keys n)=1 then [n] else [] := by
  by_cases h : counts (keys n)=1 <;> simp [good,List.range_succ,List.filter_append,h]

theorem bad_succ (keys counts : ℕ → ℕ) (n : ℕ) :
    bad keys counts (n+1)=bad keys counts n++if counts (keys n)=1 then [] else [n] := by
  by_cases h : counts (keys n)=1 <;> simp [bad,List.range_succ,List.filter_append,h]

def roundBody : Stmt :=
  .set 8 (M (v 0 +' v 7)) ;;
  .set 9 (M (v 2 +' v 8)) ;;
  .ite (v 9 =' k 1)
    (.store (v 4 +' v 5) (v 7) ;; .set 5 (v 5 +' k 1))
    (.store (v 4 +' v 1 +' v 6) (v 7) ;; .set 6 (v 6 +' k 1))

def body : Stmt := .set 5 (k 0) ;; .set 6 (k 0) ;; .for 7 (v 1) roundBody ;; .set 0 (v 6)
def time (n : ℕ) : ℕ := 200*n+100

def Inv (μ : ℕ → ℤ) (keyBase n hist q out : ℕ) (keys counts : ℕ → ℕ) (i : ℕ) (σ : State) : Prop :=
  ∃ key count : ℤ, ∃ ν : ℕ → ℤ,
    σ=⟨frame [keyBase,n,hist,q,out,(good keys counts i).length,(bad keys counts i).length,i,key,count],ν⟩ ∧
    Seg ν out (cells (good keys counts i)) ∧ Seg ν (out+n) (cells (bad keys counts i)) ∧
    SameOutside μ ν out (2*n)

variable {lim : Limits} {P : Program}

theorem meets {pMain keyBase n hist q out d : ℕ} (hmain : P[pMain]?=some body)
    (μ : ℕ → ℤ) (keys counts : ℕ → ℕ)
    (hw : (lim.space : ℤ)≤lim.word)
    (hkeysSpace : keyBase+n≤out) (hhistSpace : hist+q≤out) (hout : out+2*n≤lim.space)
    (hkeys : ∀ i<n, keys i<q)
    (hread : ∀ i<n, μ (keyBase+i)=(keys i : ℤ))
    (hcounts : ∀ k<q, μ (hist+k)=(counts k : ℤ))
    (hcountWord : ∀ k<q, (counts k : ℤ)≤lim.word)
    (hone : (1 : ℤ)≤lim.word) :
    Meets lim P pMain d [keyBase,n,hist,q,out] μ (time n)
      (fun r ν => r=((bad keys counts n).length : ℤ) ∧
        Seg ν out (cells (good keys counts n)) ∧ Seg ν (out+n) (cells (bad keys counts n)) ∧
        SameOutside μ ν out (2*n)) := by
  apply Meets.of_body hmain
  unfold body time
  (focus
    (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
    refine Ends.setToThen (0) ?_ ?_ ?_
    on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] <;> first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega)))
    on_goal -1 => (focus
                    try have := Std.space_le (by assumption)
                    try have := Std.const_le (by assumption)
                    simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
    try with_unfolding_none refine Ends.skip ?_)
  (focus
    (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
    refine Ends.setToThen (0) ?_ ?_ ?_
    on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] <;> first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega)))
    on_goal -1 => (focus
                    try have := Std.space_le (by assumption)
                    try have := Std.const_le (by assumption)
                    simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
    try with_unfolding_none refine Ends.skip ?_)
  refine Ends.pieceThen (Ends.for (T := 200*n+30)
    (Q := Inv μ keyBase n hist q out keys counts n)
    (Inv μ keyBase n hist q out keys counts) n 150
    ?start ?round ?done ?bound (hT := by (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] <;> first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega))))) ?after (hT := by (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] <;> first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega))))
  case start =>
    refine ⟨0,0,μ,?_,Seg.nil,Seg.nil,SameOn.refl⟩
    simp [update_frame_setLocal]
    change frame [(keyBase : ℤ),n,hist,q,out,0,0,0]=
      frame ([(keyBase : ℤ),n,hist,q,out,0,0,0]++[0,0])
    exact (frame_append_zeros _ 2).symm
  case round =>
    rintro i _ hi _ ⟨key,count,ν,rfl,hGood,hBad,H⟩
    have hg := (lengths keys counts i).1
    have hb := (lengths keys counts i).2
    have hk := hkeys i hi
    have hKeyRead : ν (keyBase+i)=(keys i : ℤ) := by rw [H _ (Or.inl (by omega)),hread i hi]
    have hCountRead : ν (hist+keys i)=(counts (keys i) : ℤ) := by rw [H _ (Or.inl (by omega)),hcounts _ hk]
    have hCountWord := hcountWord _ hk
    unfold roundBody
    (focus
      (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
      refine Ends.setToThen (keys i : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hKeyRead] <;> first | omega | (ring_nf; omega)) | omega | (simp [hKeyRead] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => (focus
                      try have := Std.space_le (by assumption)
                      try have := Std.const_le (by assumption)
                      simp [Limits.Addr, abs_le, -abs_mul, hKeyRead] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
    (focus
      (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
      refine Ends.setToThen (counts (keys i) : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hCountRead] <;> first | omega | (ring_nf; omega)) | omega | (simp [hCountRead] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => (focus
                      try have := Std.space_le (by assumption)
                      try have := Std.const_le (by assumption)
                      simp [Limits.Addr, abs_le, -abs_mul, hCountRead] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
    (focus
      (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
      refine Ends.iteIffThen (counts (keys i)=1) (fun hc => ?_) (fun hnc => ?_) ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] <;> first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => (focus
                      try have := Std.space_le (by assumption)
                      try have := Std.const_le (by assumption)
                      simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
      all_goals (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_))
    · have hGoodNext : good keys counts (i+1)=good keys counts i++[i] := by simp [good_succ,hc]
      have hBadNext : bad keys counts (i+1)=bad keys counts i := by simp [bad_succ,hc]
      (focus
        (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
        refine Ends.storeToThen (out+(good keys counts i).length) (i : ℕ) ?_ ?_ ?_
        on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] <;> first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega)))
        on_goal -1 => (focus
                        try have := Std.space_le (by assumption)
                        try have := Std.const_le (by assumption)
                        simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
        try with_unfolding_none refine Ends.skip ?_)
      (focus
        (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
        refine Ends.setToThen ((good keys counts i).length+1 : ℕ) ?_ ?_ ?_
        on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] <;> first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega)))
        on_goal -1 => (focus
                        try have := Std.space_le (by assumption)
                        try have := Std.const_le (by assumption)
                        simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
        try with_unfolding_none refine Ends.skip ?_)
      refine ⟨by simp,(keys i : ℤ),(counts (keys i) : ℤ),
        Function.update ν (out+(good keys counts i).length) (i : ℤ),?_,?_,?_,?_⟩
      · simp [update_frame_setLocal,hGoodNext,hBadNext]
      · simpa [hGoodNext,cells,List.map_append] using hGood.snoc (i : ℤ)
      · rw [hBadNext]
        exact hBad.update_out (Or.inl (by omega)) _
      · exact H.update ⟨by omega,by omega⟩ _
    · have hGoodNext : good keys counts (i+1)=good keys counts i := by simp [good_succ,hnc]
      have hBadNext : bad keys counts (i+1)=bad keys counts i++[i] := by simp [bad_succ,hnc]
      (focus
        (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
        refine Ends.storeToThen (out+n+(bad keys counts i).length) (i : ℕ) ?_ ?_ ?_
        on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] <;> first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega)))
        on_goal -1 => (focus
                        try have := Std.space_le (by assumption)
                        try have := Std.const_le (by assumption)
                        simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
        try with_unfolding_none refine Ends.skip ?_)
      (focus
        (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
        refine Ends.setToThen ((bad keys counts i).length+1 : ℕ) ?_ ?_ ?_
        on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] <;> first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega)))
        on_goal -1 => (focus
                        try have := Std.space_le (by assumption)
                        try have := Std.const_le (by assumption)
                        simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
        try with_unfolding_none refine Ends.skip ?_)
      refine ⟨by simp,(keys i : ℤ),(counts (keys i) : ℤ),
        Function.update ν (out+n+(bad keys counts i).length) (i : ℤ),?_,?_,?_,?_⟩
      · simp [update_frame_setLocal,hGoodNext,hBadNext]
      · rw [hGoodNext]
        exact hGood.update_out (Or.inr (by simp [cells]; omega)) _
      · simpa [hBadNext,cells,List.map_append] using hBad.snoc (i : ℤ)
      · exact H.update ⟨by omega,by omega⟩ _
  case done => intro σ _ H; exact H
  case bound =>
    rintro i _ hi _ ⟨key,count,ν,rfl,hGood,hBad,H⟩
    (focus
      try have := Std.space_le (by assumption)
      try have := Std.const_le (by assumption)
      simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
  case after =>
    rintro _ ⟨key,count,ν,rfl,hGood,hBad,H⟩
    have hb := (lengths keys counts n).2
    (focus
      (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
      refine Ends.setToThen ((bad keys counts n).length : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] <;> first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => (focus
                      try have := Std.space_le (by assumption)
                      try have := Std.const_le (by assumption)
                      simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
    exact ⟨by simp,hGood,hBad,H⟩

end ThreeSum.LightOriginalBucketFilter
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/


