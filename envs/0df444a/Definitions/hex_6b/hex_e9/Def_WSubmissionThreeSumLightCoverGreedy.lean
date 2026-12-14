-- Prove2me | Definitions.hex_6b.hex_e9.Def_WSubmissionThreeSumLightCoverGreedy
-- name    : WSubmissionThreeSumLightCoverGreedy
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-14T16:10:53.898483+00:00
-- url     : https://prove2.me/theorems/6be91f5f-cf91-555b-93a4-32272fa6c232
-- title:
--   W module Submission.ThreeSum.LightCoverGreedy
-- statement:
--   Deterministic integer 3SUM in O(n^1.9202794081847461) word-RAM time: a single word-RAM program decides 3SUM on every instance, and for every kappa its running time is O(n^r) with r = 19202794081847461/10^16 on inputs of polynomial magnitude, for all sufficiently large word sizes. The internal threshold is 1920279408184742288378697551909589122/10^36, strictly below the stated rational. mvp593/math 3sum.
-- source:
--   mvp593/math 3sum/publish (Apache-2.0; Wang Jiong-han weighted cache, c0ldzy17/floration ternary construction, Wharton/Bojnal; benchmark Alman-Vassilevska Williams via Anthropic). Lean v4.33.1 native. Internal exponent 1920279408184742288378697551909589122/10^36; mission specialization at 19202794081847461/10^16 by norm_num.

import Definitions.hex_b6.hex_67.Def_WSubmissionThreeSumLightCoverSelect
import Definitions.hex_60.hex_92.Def_WSubmissionThreeSumLightCoverUpdate
import Definitions.hex_e2.hex_78.Def_WSubmissionThreeSumBooleanGreedy
import Definitions.hex_e5.hex_c1.Def_WSubmissionThreeSumApspLangLibCopy
import Definitions.hex_8d.hex_b2.Def_WSubmissionThreeSumApspLangLibSeg
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

/-!
# An actual exhaustive finite greedy-cover program

The candidate matrix is read-only. The routine initializes active targets,
computes every candidate score, chooses the first maximum, stores the
chosen index, and removes its covered targets. Its output is exactly the
pre-existing `Cover.greedyChoices` list, including repeated occurrences.
-/

namespace ThreeSum.LightCoverGreedy

open Light BooleanGreedy

set_option maxHeartbeats 1200000
set_option maxRecDepth 5000

def out (activePtr rows cols : ℕ) : ℕ := activePtr+cols+rows

def total (rows cols rounds : ℕ) : ℕ := cols+rows+rounds

def roundBody (pSelect pUpdate : ℕ) : Stmt :=
  .call pSelect [v 0,v 1,v 5,v 2,v 3] 8 ;;
  .store (v 6 +' v 7) (v 8) ;;
  .call pUpdate [v 0 +' v 8 *' v 3,v 1,v 3] 9

def body (pFill pSelect pUpdate : ℕ) : Stmt :=
  .set 5 (v 1 +' v 3) ;;
  .set 6 (v 5 +' v 2) ;;
  .call pFill [v 1,v 3,k 1] 9 ;;
  .for 7 (v 4) (roundBody pSelect pUpdate) ;;
  .set 0 (v 6)

def roundTime (rows cols : ℕ) : ℕ :=
  LightCoverSelect.time rows cols+LightCoverUpdate.time cols+200

def time (rows cols rounds : ℕ) : ℕ :=
  fillTime cols+rounds*(roundTime rows cols+8)+100

def Inv (μ : ℕ → ℤ) (matrix : ℕ → ℕ → ℕ)
    (src activePtr rows cols rounds i : ℕ) (σ : State) : Prop :=
  ∃ (r v : ℤ) (μ' : ℕ → ℤ),
    σ = ⟨frame [src,activePtr,rows,cols,rounds,activePtr+cols,out activePtr rows cols,i,r,v],μ'⟩ ∧
    (∀ j < cols, μ' (activePtr+j) = (active matrix rows cols i j : ℤ)) ∧
    Seg μ' (out activePtr rows cols) ((choices matrix rows cols i).map (fun x : ℕ => (x : ℤ))) ∧
    SameOutside μ μ' activePtr (total rows cols rounds)

structure Procs (P : Program) (pMain : ℕ) where
  pFill : ℕ
  pSelect : ℕ
  pUpdate : ℕ
  fill : P[pFill]? = some fillBody
  select : LightCoverSelect.Procs P pSelect
  update : P[pUpdate]? = some LightCoverUpdate.body
  main : P[pMain]? = some (body pFill pSelect pUpdate)

variable {lim : Limits} {P : Program} {d : ℕ}

theorem Procs.meets {pMain : ℕ} (S : Procs P pMain)
    {μ : ℕ → ℤ} {src activePtr rows cols rounds : ℕ}
    (matrix : ℕ → ℕ → ℕ)
    (hw : (lim.space : ℤ) ≤ lim.word) (hd : d+2 < lim.depth)
    (hrows : 0 < rows)
    (hsrc : src+rows*cols ≤ activePtr)
    (hspace : activePtr+total rows cols rounds ≤ lim.space)
    (hread : ∀ i < rows, ∀ j < cols, μ (src+i*cols+j) = (matrix i j : ℤ))
    (hmatrix : ∀ i < rows, ∀ j < cols, matrix i j ≤ 1)
    (hword : (1 : ℤ) ≤ lim.word) :
    Meets lim P pMain d [src,activePtr,rows,cols,rounds] μ (time rows cols rounds)
      (fun r μ' => r = (out activePtr rows cols : ℤ) ∧
        Seg μ' (out activePtr rows cols) ((choices matrix rows cols rounds).map (fun x : ℕ => (x : ℤ))) ∧
        (∀ j < cols, μ' (activePtr+j) = (active matrix rows cols rounds j : ℤ)) ∧
        SameOutside μ μ' activePtr (total rows cols rounds)) := by
  have hspace' : activePtr+cols+rows+rounds ≤ lim.space := by simpa [total,Nat.add_assoc] using hspace
  have hworkSpace : activePtr+cols+rows ≤ lim.space := by omega
  have hactiveSpace : activePtr+cols ≤ lim.space := by omega
  have houtSpace : out activePtr rows cols+rounds ≤ lim.space := by simpa [out] using hspace'
  apply Meets.of_body S.main
  unfold body time
  (focus
    (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
    refine Ends.setToThen (activePtr+cols : ℕ) ?_ ?_ ?_
    on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, out,roundTime] <;> first | omega | (ring_nf; omega)) | omega | (simp [out,roundTime] <;> first | omega | (ring_nf; omega)))
    on_goal -1 => (focus
                    try have := Std.space_le (by assumption)
                    try have := Std.const_le (by assumption)
                    simp [Limits.Addr, abs_le, -abs_mul, out,roundTime] <;> omega)
    try with_unfolding_none refine Ends.skip ?_)
  (focus
    (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
    refine Ends.setToThen (out activePtr rows cols : ℕ) ?_ ?_ ?_
    on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, out,roundTime] <;> first | omega | (ring_nf; omega)) | omega | (simp [out,roundTime] <;> first | omega | (ring_nf; omega)))
    on_goal -1 => (focus
                    try have := Std.space_le (by assumption)
                    try have := Std.const_le (by assumption)
                    simp [Limits.Addr, abs_le, -abs_mul, out,roundTime] <;> omega)
    try with_unfolding_none refine Ends.skip ?_)
  (focus
    (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
    first | refine Ends.callToThen (fill_meets (d := d+1) (μ := μ) (dst := activePtr) (n := cols) (x := 1) S.fill hw hactiveSpace _ (by omega)) ?_ ?_ ?_ ?_ | refine Ends.callToThen (fill_meets (d := d+1) (μ := μ) (dst := activePtr) (n := cols) (x := 1) S.fill hw hactiveSpace) ?_ ?_ ?_ ?_
    on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, out,roundTime] <;> first | omega | (ring_nf; omega)) | omega | (simp [out,roundTime] <;> first | omega | (ring_nf; omega)))
    on_goal -1 => omega
    on_goal -1 => (focus
                    try have := Std.space_le (by assumption)
                    try have := Std.const_le (by assumption)
                    simp [Limits.Addr, abs_le, -abs_mul, out,roundTime] <;> omega)
    on_goal -1 => (rintro vf μ₁ ⟨hfill,hkept⟩ <;> try with_unfolding_none refine Ends.skip ?_))
  refine Ends.pieceThen (Ends.for (T := rounds*(roundTime rows cols+8)+6)
    (Q := fun σ => Inv μ matrix src activePtr rows cols rounds rounds σ)
    (Inv μ matrix src activePtr rows cols rounds) rounds (roundTime rows cols)
    ?_ ?_ ?_ ?_ (hT := by (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, roundTime] <;> first | omega | (ring_nf; omega)) | omega | (simp [roundTime] <;> first | omega | (ring_nf; omega))))) ?_
  · refine ⟨0,vf,μ₁,?_,?_,?_,?_⟩
    · simp [Inv,update_frame_setLocal,out]
    · intro j hj
      rw [active_zero hj]
      exact (hfill j (by simpa using hj)).trans (List.getElem_replicate ..)
    · simp [choices,Cover.greedyChoices]
    · exact hkept.mono le_rfl (by unfold total; omega)
  · rintro i _ hi _ ⟨r,v,μ',rfl,hactive,written,kept⟩
    have hmread : ∀ a < rows, ∀ j < cols, μ' (src+a*cols+j) = (matrix a j : ℤ) := by
      intro a ha j hj
      have hm : (a+1)*cols ≤ rows*cols := Nat.mul_le_mul_right cols (by omega)
      have haddr : src+a*cols+j < activePtr := by nlinarith
      rw [kept _ (Or.inl haddr)]
      exact hread a ha j hj
    have hchoice := choice_lt (matrix := matrix) (cols := cols) hrows i
    have hcWord : (choice matrix rows cols i : ℤ) ≤ lim.word := by
      have hh : choice matrix rows cols i ≤ lim.space := by omega
      exact (Int.ofNat_le.mpr hh).trans hw
    unfold roundBody
    have hs := S.select.meets (d := d+1) (μ := μ')
      (src := src) (activePtr := activePtr) (work := activePtr+cols) (rows := rows) (cols := cols)
      matrix (active matrix rows cols i) hw (by omega) hrows (by omega) le_rfl
      hworkSpace hmread hactive hmatrix (fun j _ => active_le matrix rows cols i j) hword
    (focus
      (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
      first | refine Ends.callToThen (hs _ (by omega)) ?_ ?_ ?_ ?_ | refine Ends.callToThen (hs) ?_ ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, roundTime,LightCoverSelect.time,LightCoverScores.time,LightBooleanDot.time, LightCoverUpdate.time,LightMinimum.time,out] <;> first | omega | (ring_nf; omega)) | omega | (simp [roundTime,LightCoverSelect.time,LightCoverScores.time,LightBooleanDot.time, LightCoverUpdate.time,LightMinimum.time,out] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => omega
      on_goal -1 => (focus
                      try have := Std.space_le (by assumption)
                      try have := Std.const_le (by assumption)
                      simp [Limits.Addr, abs_le, -abs_mul, roundTime,LightCoverSelect.time,LightCoverScores.time,LightBooleanDot.time, LightCoverUpdate.time,LightMinimum.time,out] <;> omega)
      on_goal -1 => (rintro selected μ₂ ⟨hselected,hkeep₂⟩ <;> try with_unfolding_none refine Ends.skip ?_))
    have hselected' : selected = (choice matrix rows cols i : ℤ) := by
      rw [hselected,choice_eq_least hrows hmatrix i]
    have hactive₂ : ∀ j < cols, μ₂ (activePtr+j) = (active matrix rows cols i j : ℤ) := by
      intro j hj
      rw [hkeep₂ _ (Or.inl (by omega))]
      exact hactive j hj
    have hwritten₂ : Seg μ₂ (out activePtr rows cols)
        ((choices matrix rows cols i).map (fun x : ℕ => (x : ℤ))) :=
      written.of_sameOutside hkeep₂ (Or.inr (by unfold out; omega))
    have hkeep₂full : SameOutside μ μ₂ activePtr (total rows cols rounds) := by
      intro a ha
      rw [hkeep₂ _ (by unfold total at ha; omega)]
      exact kept a ha
    (focus
      (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
      refine Ends.storeToThen (out activePtr rows cols+i) (choice matrix rows cols i : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hselected',roundTime,LightCoverSelect.time,LightCoverScores.time,LightBooleanDot.time, LightCoverUpdate.time,LightMinimum.time,out] <;> first | omega | (ring_nf; omega)) | omega | (simp [hselected',roundTime,LightCoverSelect.time,LightCoverScores.time,LightBooleanDot.time, LightCoverUpdate.time,LightMinimum.time,out] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => (focus
                      try have := Std.space_le (by assumption)
                      try have := Std.const_le (by assumption)
                      simp [Limits.Addr, abs_le, -abs_mul, hselected',roundTime,LightCoverSelect.time,LightCoverScores.time,LightBooleanDot.time, LightCoverUpdate.time,LightMinimum.time,out] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
    let μ₃ := Function.update μ₂ (out activePtr rows cols+i) (choice matrix rows cols i : ℤ)
    have hchoices₃ : Seg μ₃ (out activePtr rows cols)
        ((choices matrix rows cols (i+1)).map (fun x : ℕ => (x : ℤ))) := by
      have hh := hwritten₂.snoc (choice matrix rows cols i : ℤ)
      simpa [choices_succ,List.map_append,List.map_singleton,choices_length,μ₃] using hh
    have hactive₃ : ∀ j < cols, μ₃ (activePtr+j) = (active matrix rows cols i j : ℤ) := by
      intro j hj
      rw [show μ₃ (activePtr+j) = μ₂ (activePtr+j) by
        unfold μ₃; rw [Function.update_of_ne (by unfold out; omega)]]
      exact hactive₂ j hj
    have hkeep₃ : SameOutside μ μ₃ activePtr (total rows cols rounds) :=
      hkeep₂full.update ⟨by unfold out; omega,by unfold out total; omega⟩ _
    have hmul : (choice matrix rows cols i+1)*cols ≤ rows*cols := Nat.mul_le_mul_right cols (by omega)
    have hrow : src+choice matrix rows cols i*cols+cols ≤ activePtr := by nlinarith
    have hrowSpace : src+choice matrix rows cols i*cols+cols ≤ lim.space := by omega
    have hrowRead : ∀ j < cols,
        μ₃ (src+choice matrix rows cols i*cols+j) = (matrix (choice matrix rows cols i) j : ℤ) := by
      intro j hj
      rw [hkeep₃ _ (Or.inl (by omega))]
      exact hread _ hchoice j hj
    have hmulWord : ((choice matrix rows cols i*cols : ℕ) : ℤ) ≤ lim.word := by
      have hh : choice matrix rows cols i*cols ≤ lim.space := by omega
      exact (Int.ofNat_le.mpr hh).trans hw
    have haddr : ((src : ℤ)+(choice matrix rows cols i : ℤ)*cols).toNat =
        src+choice matrix rows cols i*cols := by
      rw [← Nat.cast_mul,← Nat.cast_add,Int.toNat_natCast]
    have hu := LightCoverUpdate.meets (d := d+1) (μ := μ₃)
      (row := src+choice matrix rows cols i*cols) (activePtr := activePtr) (n := cols)
      S.update (matrix (choice matrix rows cols i)) (active matrix rows cols i) hw hrowSpace
      hactiveSpace (Or.inl hrow) hrowRead hactive₃ (hmatrix _ hchoice)
      (fun j _ => active_le matrix rows cols i j) hword
    (focus
      (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
      first | refine Ends.callToThen (hu _ (by omega)) ?_ ?_ ?_ ?_ | refine Ends.callToThen (hu) ?_ ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hselected',haddr,μ₃,roundTime,LightCoverSelect.time,LightCoverScores.time, LightBooleanDot.time,LightCoverUpdate.time,LightMinimum.time,out] <;> first | omega | (ring_nf; omega)) | omega | (simp [hselected',haddr,μ₃,roundTime,LightCoverSelect.time,LightCoverScores.time, LightBooleanDot.time,LightCoverUpdate.time,LightMinimum.time,out] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => omega
      on_goal -1 => (focus
                      try have := Std.space_le (by assumption)
                      try have := Std.const_le (by assumption)
                      simp [Limits.Addr, abs_le, -abs_mul, hselected',haddr,μ₃,roundTime,LightCoverSelect.time,LightCoverScores.time, LightBooleanDot.time,LightCoverUpdate.time,LightMinimum.time,out] <;> omega)
      on_goal -1 => (rintro vnew μ₄ ⟨hnewActive,hkeep₄⟩ <;> try with_unfolding_none refine Ends.skip ?_))
    refine ⟨by simp,selected,vnew,μ₄,by simp [update_frame_setLocal],?_,?_,?_⟩
    · intro j hj
      rw [hnewActive j hj,active_succ hrows hmatrix i j hj]
    · exact hchoices₃.of_sameOutside hkeep₄ (Or.inr (by unfold out; omega))
    · intro a ha
      rw [hkeep₄ _ (by unfold total at ha; omega)]
      exact hkeep₃ a ha
  · intro σ hcounter hshape
    exact hshape
  · rintro i _ _ _ ⟨r,v,μ',rfl,_,_,_⟩
    simp
  · rintro σ ⟨r,v,μ',rfl,hactive,written,kept⟩
    (focus
      (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
      refine Ends.setToThen (out activePtr rows cols : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, out,roundTime] <;> first | omega | (ring_nf; omega)) | omega | (simp [out,roundTime] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => (focus
                      try have := Std.space_le (by assumption)
                      try have := Std.const_le (by assumption)
                      simp [Limits.Addr, abs_le, -abs_mul, out,roundTime] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
    exact ⟨rfl,written,hactive,kept⟩

def program : Program :=
  [body 1 2 6,fillBody,LightCoverSelect.body 3 5,LightCoverScores.body 4,
    LightBooleanDot.body,LightMinimum.body,LightCoverUpdate.body]

def programProcs : Procs program 0 :=
  ⟨1,2,6,rfl,⟨3,4,5,rfl,rfl,rfl,rfl⟩,rfl,rfl⟩

theorem program_meets
    {μ : ℕ → ℤ} {src activePtr rows cols rounds : ℕ}
    (matrix : ℕ → ℕ → ℕ)
    (hw : (lim.space : ℤ) ≤ lim.word) (hd : d+2 < lim.depth)
    (hrows : 0 < rows)
    (hsrc : src+rows*cols ≤ activePtr)
    (hspace : activePtr+total rows cols rounds ≤ lim.space)
    (hread : ∀ i < rows, ∀ j < cols, μ (src+i*cols+j) = (matrix i j : ℤ))
    (hmatrix : ∀ i < rows, ∀ j < cols, matrix i j ≤ 1)
    (hword : (1 : ℤ) ≤ lim.word) :
    Meets lim program 0 d [src,activePtr,rows,cols,rounds] μ (time rows cols rounds)
      (fun r μ' => r = (out activePtr rows cols : ℤ) ∧
        Seg μ' (out activePtr rows cols) ((choices matrix rows cols rounds).map (fun x : ℕ => (x : ℤ))) ∧
        (∀ j < cols, μ' (activePtr+j) = (active matrix rows cols rounds j : ℤ)) ∧
        SameOutside μ μ' activePtr (total rows cols rounds)) :=
  programProcs.meets matrix hw hd hrows hsrc hspace hread hmatrix hword

end ThreeSum.LightCoverGreedy
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/


