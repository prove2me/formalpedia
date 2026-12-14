-- Prove2me | Definitions.hex_17.hex_0d.Def_WSubmissionThreeSumLightBandPartition
-- name    : WSubmissionThreeSumLightBandPartition
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-14T14:23:22.85988+00:00
-- url     : https://prove2.me/theorems/170d701c-a842-5a06-8901-fa31d35dd441
-- title:
--   W module Submission.ThreeSum.LightBandPartition
-- statement:
--   Deterministic integer 3SUM in O(n^1.9202794081847461) word-RAM time: a single word-RAM program decides 3SUM on every instance, and for every kappa its running time is O(n^r) with r = 19202794081847461/10^16 on inputs of polynomial magnitude, for all sufficiently large word sizes. The internal threshold is 1920279408184742288378697551909589122/10^36, strictly below the stated rational. mvp593/math 3sum.
-- source:
--   mvp593/math 3sum/publish (Apache-2.0; Wang Jiong-han weighted cache, c0ldzy17/floration ternary construction, Wharton/Bojnal; benchmark Alman-Vassilevska Williams via Anthropic). Lean v4.33.1 native. Internal exponent 1920279408184742288378697551909589122/10^36; mission specialization at 19202794081847461/10^16 by norm_num.

import Definitions.hex_15.hex_68.Def_WSubmissionThreeSumBandPartition
import Definitions.hex_f3.hex_58.Def_WSubmissionThreeSumLightSmallDivide
import Definitions.hex_e5.hex_c1.Def_WSubmissionThreeSumApspLangLibCopy
import Definitions.hex_8d.hex_b2.Def_WSubmissionThreeSumApspLangLibSeg
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

/-!
# Constructing consecutive band endpoints in actual memory

The program computes the number of bands itself. Its quotient loop is charged
linearly in that number, and both endpoint passes issue bounded-address
loads from the sorted source. Output arrays reserve `n` cells each; only the
computed band count is populated.
-/

namespace ThreeSum.LightBandPartition

open Light ThreeSum.BandPartition

variable {lim : Limits} {P : Program}

def lowerBody : Stmt :=
  pass 4 (v 2) (v 1) (M (v 0 +' v 4 *' v 3))

def lowerTime (m : ℕ) : ℕ := 25*m+6

theorem lower_meets {p src dst n g d : ℕ} (hp : P[p]? = some lowerBody)
    (μ : ℕ → ℤ) (f : ℕ → ℤ)
    (hw : (lim.space : ℤ) ≤ lim.word) (hg : 0 < g)
    (hsrc : src+n ≤ dst) (hdst : dst+size n g ≤ lim.space)
    (hread : ∀ i < n, μ (src+i) = f i) :
    Meets lim P p d [src,dst,size n g,g] μ (lowerTime (size n g))
      (fun _ μ' => (∀ i < size n g, μ' (dst+i) = f (start g i)) ∧
        SameOutside μ μ' dst (size n g)) := by
  apply Meets.of_body hp
  unfold lowerBody
  refine Ends.pass (fun i => f (start g i)) (fun i hi => ?_)
    ⟨fun i hi => by exact wrote_done (μ := μ) (dst := dst) (f := fun i => f (start g i)) hi,
      by ((try refine SameOn.cell ?_) <;> (intro x hx) <;> first | (((repeat ((with_reducible rename SameOn _ _ _ => h) <;> (try have := h x (by omega)) <;> revert h)) <;> intros <;> try simp only [Function.update_apply, wrote] at *) <;> omega) | (simp [] at hx <;> ((repeat ((with_reducible rename SameOn _ _ _ => h) <;> (try have := h x (by omega)) <;> revert h)) <;> intros <;> try simp only [Function.update_apply, wrote] at *) <;> omega) | (((repeat ((with_reducible rename SameOn _ _ _ => h) <;> (try have := h x (by omega)) <;> revert h)) <;> intros <;> try simp only [Function.update_apply, wrote] at *) <;> fail "The cell x may have changed. Each equation ν' x = ν x above comes from a promise SameOn K ν ν' whose condition holds at x. Look for the promise without an equation: its condition K x does not follow from the hypotheses."))⟩ hw hdst rfl rfl (hT := by (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, lowerTime] <;> first | omega | (ring_nf; omega)) | omega | (simp [lowerTime] <;> first | omega | (ring_nf; omega))))
  have hidx : i*g < n := start_lt hg hi
  have haddr : ((src : ℤ)+(i : ℤ)*(g : ℤ)).toNat = src+i*g := by
    rw [← Nat.cast_mul,toNat_natCast_add_natCast]
  have hr : wrote μ dst (fun i => f (start g i)) i (src+i*g) = f (start g i) := by
    rw [wrote_rest (by omega)]
    exact hread _ hidx
  have hmulN : (0 : ℤ) ≤ (i : ℤ)*(g : ℤ) := by positivity
  have hmulBound : (i : ℤ)*(g : ℤ) < (n : ℤ) := by exact_mod_cast hidx
  (focus
    try have := Std.space_le (by assumption)
    try have := Std.const_le (by assumption)
    simp [Limits.Addr, abs_le, -abs_mul, haddr,hr] <;> omega)

def upperBody : Stmt :=
  .for 5 (v 4) (
    .set 6 ((v 5 +' k 1) *' v 2) ;;
    .ite (v 1 <' v 6) (.set 6 (v 1)) .skip ;;
    .store (v 3 +' v 5) (M (v 0 +' v 6 -' k 1)))

def upperTime (m : ℕ) : ℕ := 100*m+6

theorem upper_meets {p src dst n g d : ℕ} (hp : P[p]? = some upperBody)
    (μ : ℕ → ℤ) (f : ℕ → ℤ)
    (hw : (lim.space : ℤ) ≤ lim.word) (hg : 0 < g)
    (hsrc : src+n ≤ dst) (hdst : dst+size n g ≤ lim.space)
    (hword : ((n+g+2 : ℕ) : ℤ) ≤ lim.word)
    (hread : ∀ i < n, μ (src+i) = f i) :
    Meets lim P p d [src,n,g,dst,size n g] μ (upperTime (size n g))
      (fun _ μ' => (∀ i < size n g, μ' (dst+i) = f (stop n g i-1)) ∧
        SameOutside μ μ' dst (size n g)) := by
  let F := fun i => f (stop n g i-1)
  apply Meets.of_body hp
  unfold upperBody upperTime
  refine Ends.for
    (fun i σ => ∃ q : ℕ,
      σ = ⟨frame [src,n,g,dst,size n g,i,q],wrote μ dst F i⟩)
    (size n g) 92 ?start ?round ?done ?bound
  case start =>
    refine ⟨0,?_⟩
    simp [update_frame_setLocal,wrote_zero]
    simpa using (frame_append_zeros [src,n,g,dst,size n g,0] 1).symm
  case round =>
    rintro i _ hi _ ⟨q,rfl⟩
    have hidx : i*g < n := start_lt hg hi
    have hsmall : size n g ≤ n := size_le _ _
    have hnextBound : (i+1)*g ≤ n+g := by nlinarith
    have hnextNonneg : (0 : ℤ) ≤ ((i : ℤ)+1)*(g : ℤ) := by positivity
    have hnextWord : ((i : ℤ)+1)*(g : ℤ) ≤ lim.word := by
      exact (by exact_mod_cast (show (i+1)*g ≤ n+g+2 by omega) :
        ((i : ℤ)+1)*(g : ℤ) ≤ ((n+g+2 : ℕ) : ℤ)).trans hword
    have hstopN := stop_le n g i
    have hstopPos : 0 < stop n g i := by have := start_lt_stop hg hi; omega
    have hstopI := stop_sub_one_lt hg hi
    have hstore (q : ℕ) (hq : q = stop n g i) :
        Ends lim P d (.store (v 3 +' v 5) (M (v 0 +' v 6 -' k 1)))
          ⟨frame [src,n,g,dst,size n g,i,q],wrote μ dst F i⟩ 40
          (fun σ => σ.loc 5 = (i : ℤ) ∧ ∃ r : ℕ,
            {σ with loc := Function.update σ.loc 5 ((i : ℤ)+1)} =
              ⟨frame [src,n,g,dst,size n g,i+1,r],wrote μ dst F (i+1)⟩) := by
      subst q
      have haddr : ((src : ℤ)+(stop n g i : ℤ)-1).toNat = src+(stop n g i-1) := by
        rw [show (src : ℤ)+(stop n g i : ℤ)-1 = ((src+(stop n g i-1) : ℕ) : ℤ) by omega,
          Int.toNat_natCast]
      have hr : wrote μ dst F i (src+(stop n g i-1)) = F i := by
        rw [wrote_rest (by omega)]
        exact hread _ hstopI
      (focus
        (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
        refine Ends.storeToThen (dst+i) (F i) ?_ ?_ ?_
        on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, haddr,hr] <;> first | omega | (ring_nf; omega)) | omega | (simp [haddr,hr] <;> first | omega | (ring_nf; omega)))
        on_goal -1 => (focus
                        try have := Std.space_le (by assumption)
                        try have := Std.const_le (by assumption)
                        simp [Limits.Addr, abs_le, -abs_mul, haddr,hr] <;> omega)
        try with_unfolding_none refine Ends.skip ?_)
      exact ⟨by simp,stop n g i,by simp [update_frame_setLocal,wrote_succ]⟩
    (focus
      (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
      refine Ends.setToThen ((i+1)*g : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] <;> first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => (focus
                      try have := Std.space_le (by assumption)
                      try have := Std.const_le (by assumption)
                      simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
    (focus
      (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
      refine Ends.iteIffThen ((n : ℤ) < (((i+1)*g : ℕ) : ℤ)) (fun hn => ?_) (fun hn => ?_) ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] <;> first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => (focus
                      try have := Std.space_le (by assumption)
                      try have := Std.const_le (by assumption)
                      simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
      all_goals (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_))
    · have hmin : stop n g i = n := by unfold stop; omega
      (focus
        (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
        refine Ends.setToThen (n : ℕ) ?_ ?_ ?_
        on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] <;> first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega)))
        on_goal -1 => (focus
                        try have := Std.space_le (by assumption)
                        try have := Std.const_le (by assumption)
                        simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
        try with_unfolding_none refine Ends.skip ?_)
      (focus (refine Ends.pieceLast (hstore n hmin.symm) (fun _ h => h) ?_; on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] <;> first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega)))))
    · have hmin : stop n g i = (i+1)*g := by unfold stop; omega
      (focus (refine Ends.pieceLast (hstore ((i+1)*g) hmin.symm) (fun _ h => h) ?_; on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] <;> first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega)))))
  case done =>
    rintro _ _ ⟨q,rfl⟩
    exact ⟨fun i hi => wrote_done (μ := μ) (dst := dst) (f := F) hi,by ((try refine SameOn.cell ?_) <;> (intro x hx) <;> first | (((repeat ((with_reducible rename SameOn _ _ _ => h) <;> (try have := h x (by omega)) <;> revert h)) <;> intros <;> try simp only [Function.update_apply, wrote] at *) <;> omega) | (simp [] at hx <;> ((repeat ((with_reducible rename SameOn _ _ _ => h) <;> (try have := h x (by omega)) <;> revert h)) <;> intros <;> try simp only [Function.update_apply, wrote] at *) <;> omega) | (((repeat ((with_reducible rename SameOn _ _ _ => h) <;> (try have := h x (by omega)) <;> revert h)) <;> intros <;> try simp only [Function.update_apply, wrote] at *) <;> fail "The cell x may have changed. Each equation ν' x = ν x above comes from a promise SameOn K ν ν' whose condition holds at x. Look for the promise without an equation: its condition K x does not follow from the hypotheses."))⟩
  case bound =>
    rintro i _ _ _ ⟨q,rfl⟩
    simp

def body (pDivide pLower pUpper : ℕ) : Stmt :=
  .ite (k 0 <' v 1)
    (.call pDivide [v 1 -' k 1,v 2] 4 ;;
      .set 4 (v 4 +' k 1) ;;
      .set 5 (v 3 +' v 1) ;;
      .call pLower [v 0,v 3,v 4,v 2] 6 ;;
      .call pUpper [v 0,v 1,v 2,v 5,v 4] 6 ;;
      .set 0 (v 4))
    (.set 0 (k 0))

def time (n g : ℕ) : ℕ :=
  LightSmallDivide.time (n-1) g+lowerTime (size n g)+upperTime (size n g)+100

theorem meets {pMain pDivide pLower pUpper src dst n g d : ℕ}
    (hmain : P[pMain]? = some (body pDivide pLower pUpper))
    (hdiv : P[pDivide]? = some LightSmallDivide.body)
    (hlower : P[pLower]? = some lowerBody) (hupper : P[pUpper]? = some upperBody)
    (μ : ℕ → ℤ) (f : ℕ → ℤ)
    (hw : (lim.space : ℤ) ≤ lim.word) (hg : 0 < g)
    (hsrc : src+n ≤ dst) (hspace : dst+2*n ≤ lim.space)
    (hword : ((n+g+2 : ℕ) : ℤ) ≤ lim.word)
    (hread : ∀ i < n, μ (src+i) = f i) (hd : d+1 ≤ lim.depth) :
    Meets lim P pMain d [src,n,g,dst] μ (time n g)
      (fun r μ' => r = (size n g : ℤ) ∧
        (∀ i < size n g, μ' (dst+i) = f (start g i)) ∧
        (∀ i < size n g, μ' (dst+n+i) = f (stop n g i-1)) ∧
        SameOutside μ μ' dst (2*n)) := by
  have hm := size_le n g
  have hdv := Nat.div_le_self (n-1) g
  apply Meets.of_body hmain
  unfold body time
  (focus
    (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
    refine Ends.iteIffThen ((0 : ℤ) < (n : ℤ)) (fun hn => ?_) (fun hn => ?_) ?_ ?_
    on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, lowerTime,upperTime,LightSmallDivide.time] <;> first | omega | (ring_nf; omega)) | omega | (simp [lowerTime,upperTime,LightSmallDivide.time] <;> first | omega | (ring_nf; omega)))
    on_goal -1 => (focus
                    try have := Std.space_le (by assumption)
                    try have := Std.const_le (by assumption)
                    simp [Limits.Addr, abs_le, -abs_mul, lowerTime,upperTime,LightSmallDivide.time] <;> omega)
    all_goals (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_))
  · have hnN : n ≠ 0 := by omega
    have hmval : size n g = (n-1)/g+1 := by simp [size,hnN]
    (focus
      (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
      first | refine Ends.callToThen (LightSmallDivide.meets (d := d+1) (a := n-1) (b := g) hdiv μ ((Int.ofNat_le.mpr (by omega : n-1+g+2 ≤ n+g+2)).trans hword) _ (by omega)) ?_ ?_ ?_ ?_ | refine Ends.callToThen (LightSmallDivide.meets (d := d+1) (a := n-1) (b := g) hdiv μ ((Int.ofNat_le.mpr (by omega : n-1+g+2 ≤ n+g+2)).trans hword)) ?_ ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, lowerTime,upperTime,LightSmallDivide.time] <;> first | omega | (ring_nf; omega)) | omega | (simp [lowerTime,upperTime,LightSmallDivide.time] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => omega
      on_goal -1 => (focus
                      try have := Std.space_le (by assumption)
                      try have := Std.const_le (by assumption)
                      simp [Limits.Addr, abs_le, -abs_mul, lowerTime,upperTime,LightSmallDivide.time] <;> omega)
      on_goal -1 => (rintro q μ₀ ⟨hq,hmem₀⟩ <;> try with_unfolding_none refine Ends.skip ?_))
    subst μ₀
    (focus
      (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
      refine Ends.setToThen (size n g : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hmval,hq,lowerTime,upperTime,LightSmallDivide.time] <;> first | omega | (ring_nf; omega)) | omega | (simp [hmval,hq,lowerTime,upperTime,LightSmallDivide.time] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => (focus
                      try have := Std.space_le (by assumption)
                      try have := Std.const_le (by assumption)
                      simp [Limits.Addr, abs_le, -abs_mul, hmval,hq,lowerTime,upperTime,LightSmallDivide.time] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
    (focus
      (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
      refine Ends.setToThen (dst+n : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, lowerTime,upperTime,LightSmallDivide.time] <;> first | omega | (ring_nf; omega)) | omega | (simp [lowerTime,upperTime,LightSmallDivide.time] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => (focus
                      try have := Std.space_le (by assumption)
                      try have := Std.const_le (by assumption)
                      simp [Limits.Addr, abs_le, -abs_mul, lowerTime,upperTime,LightSmallDivide.time] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
    (focus
      (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
      first | refine Ends.callToThen (lower_meets (d := d+1) hlower μ f hw hg hsrc (by omega) hread _ (by omega)) ?_ ?_ ?_ ?_ | refine Ends.callToThen (lower_meets (d := d+1) hlower μ f hw hg hsrc (by omega) hread) ?_ ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, lowerTime,upperTime,LightSmallDivide.time] <;> first | omega | (ring_nf; omega)) | omega | (simp [lowerTime,upperTime,LightSmallDivide.time] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => omega
      on_goal -1 => (focus
                      try have := Std.space_le (by assumption)
                      try have := Std.const_le (by assumption)
                      simp [Limits.Addr, abs_le, -abs_mul, lowerTime,upperTime,LightSmallDivide.time] <;> omega)
      on_goal -1 => (rintro unused μ₁ ⟨hlo,hkeep₁⟩ <;> try with_unfolding_none refine Ends.skip ?_))
    have hread₁ : ∀ i < n, μ₁ (src+i) = f i := by
      intro i hi
      rw [hkeep₁ (src+i) (Or.inl (by omega))]
      exact hread i hi
    (focus
      (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
      first | refine Ends.callToThen (upper_meets (d := d+1) (dst := dst+n) hupper μ₁ f hw hg (by omega) (by omega) hword hread₁ _ (by omega)) ?_ ?_ ?_ ?_ | refine Ends.callToThen (upper_meets (d := d+1) (dst := dst+n) hupper μ₁ f hw hg (by omega) (by omega) hword hread₁) ?_ ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, lowerTime,upperTime,LightSmallDivide.time] <;> first | omega | (ring_nf; omega)) | omega | (simp [lowerTime,upperTime,LightSmallDivide.time] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => omega
      on_goal -1 => (focus
                      try have := Std.space_le (by assumption)
                      try have := Std.const_le (by assumption)
                      simp [Limits.Addr, abs_le, -abs_mul, lowerTime,upperTime,LightSmallDivide.time] <;> omega)
      on_goal -1 => (rintro unused μ₂ ⟨hhi,hkeep₂⟩ <;> try with_unfolding_none refine Ends.skip ?_))
    (focus
      (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
      refine Ends.setToThen (size n g : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, lowerTime,upperTime,LightSmallDivide.time] <;> first | omega | (ring_nf; omega)) | omega | (simp [lowerTime,upperTime,LightSmallDivide.time] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => (focus
                      try have := Std.space_le (by assumption)
                      try have := Std.const_le (by assumption)
                      simp [Limits.Addr, abs_le, -abs_mul, lowerTime,upperTime,LightSmallDivide.time] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
    refine ⟨rfl,?_,hhi,?_⟩
    · intro i hi
      change μ₂ (dst+i) = _
      rw [hkeep₂ (dst+i) (Or.inl (by omega))]
      exact hlo i hi
    · intro a ha
      change μ₂ a = μ a
      rw [hkeep₂ a (by omega),hkeep₁ a (by omega)]
  · have hnN : n = 0 := by omega
    (focus
      (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
      refine Ends.setToThen (0 : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, lowerTime,upperTime,LightSmallDivide.time] <;> first | omega | (ring_nf; omega)) | omega | (simp [lowerTime,upperTime,LightSmallDivide.time] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => (focus
                      try have := Std.space_le (by assumption)
                      try have := Std.const_le (by assumption)
                      simp [Limits.Addr, abs_le, -abs_mul, lowerTime,upperTime,LightSmallDivide.time] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
    refine ⟨by simp [size,hnN],?_,?_,SameOutside.refl⟩ <;> simp [size,hnN]

def program : Program := [body 1 2 3,LightSmallDivide.body,lowerBody,upperBody]

theorem program_meets {src dst n g d : ℕ} (μ : ℕ → ℤ) (f : ℕ → ℤ)
    (hw : (lim.space : ℤ) ≤ lim.word) (hg : 0 < g)
    (hsrc : src+n ≤ dst) (hspace : dst+2*n ≤ lim.space)
    (hword : ((n+g+2 : ℕ) : ℤ) ≤ lim.word)
    (hread : ∀ i < n, μ (src+i) = f i) (hd : d+1 ≤ lim.depth) :
    Meets lim program 0 d [src,n,g,dst] μ (time n g)
      (fun r μ' => r = (size n g : ℤ) ∧
        (∀ i < size n g, μ' (dst+i) = f (start g i)) ∧
        (∀ i < size n g, μ' (dst+n+i) = f (stop n g i-1)) ∧
        SameOutside μ μ' dst (2*n)) :=
  meets rfl rfl rfl rfl μ f hw hg hsrc hspace hword hread hd

theorem time_bound (n g : ℕ) : time n g ≤ 200*n+200 := by
  have hm := size_le n g
  have hdiv := LightSmallDivide.time_bound (n-1) g
  have hsub : n-1 ≤ n := Nat.sub_le _ _
  unfold time lowerTime upperTime
  omega

end ThreeSum.LightBandPartition
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/


