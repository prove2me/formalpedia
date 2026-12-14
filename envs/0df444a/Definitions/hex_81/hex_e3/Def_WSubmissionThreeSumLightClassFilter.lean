-- Prove2me | Definitions.hex_81.hex_e3.Def_WSubmissionThreeSumLightClassFilter
-- name    : WSubmissionThreeSumLightClassFilter
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-14T13:32:05.266396+00:00
-- url     : https://prove2.me/theorems/81e3c227-b307-5104-9b82-d7dbcba13bdb
-- title:
--   W module Submission.ThreeSum.LightClassFilter
-- statement:
--   Deterministic integer 3SUM in O(n^1.9202794081847461) word-RAM time: a single word-RAM program decides 3SUM on every instance, and for every kappa its running time is O(n^r) with r = 19202794081847461/10^16 on inputs of polynomial magnitude, for all sufficiently large word sizes. The internal threshold is 1920279408184742288378697551909589122/10^36, strictly below the stated rational. mvp593/math 3sum.
-- source:
--   mvp593/math 3sum/publish (Apache-2.0; Wang Jiong-han weighted cache, c0ldzy17/floration ternary construction, Wharton/Bojnal; benchmark Alman-Vassilevska Williams via Anthropic). Lean v4.33.1 native. Internal exponent 1920279408184742288378697551909589122/10^36; mission specialization at 19202794081847461/10^16 by norm_num.

import Definitions.hex_fe.hex_42.Def_WSubmissionThreeSumLightArray
import Definitions.hex_ba.hex_ac.Def_WSubmissionThreeSumApspLangTactics
import Definitions.hex_6a.hex_7b.Def_WSubmissionThreeSumApspLangRegions
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

/-!
# Stable extraction of one color class from the original signed array

The program reads stored colors and original values. It writes a length
header followed by exactly the selected values, optionally negated. Repeated
values are preserved; deduplication belongs to the later normalization pass.
-/

namespace ThreeSum.LightClassFilter

open Light

set_option maxHeartbeats 1200000

def items (x : ℕ → ℤ) (color : ℕ → ℕ) (want : ℕ) (scale : ℤ) (n : ℕ) : List ℤ :=
  ((List.range n).filter fun i => decide (color i = want)).map fun i => scale*x i

@[simp] theorem items_zero (x : ℕ → ℤ) (color : ℕ → ℕ) (want : ℕ) (scale : ℤ) :
    items x color want scale 0 = [] := by simp [items]

theorem items_succ (x : ℕ → ℤ) (color : ℕ → ℕ) (want : ℕ) (scale : ℤ) (n : ℕ) :
    items x color want scale (n+1) =
      items x color want scale n ++ (if color n = want then [scale*x n] else []) := by
  by_cases h : color n = want <;> simp [items,List.range_succ,h]

theorem items_length_le (x : ℕ → ℤ) (color : ℕ → ℕ) (want : ℕ) (scale : ℤ) (n : ℕ) :
    (items x color want scale n).length ≤ n := by
  simpa only [items,List.length_map,List.length_range] using
    List.length_filter_le (p := fun i => decide (color i = want)) (l := List.range n)

theorem mem_items (x : ℕ → ℤ) (color : ℕ → ℕ) (want : ℕ) (scale : ℤ) (n : ℕ) (z : ℤ) :
    z ∈ items x color want scale n ↔ ∃ i, i < n ∧ color i = want ∧ scale*x i = z := by
  simp [items,and_assoc]

def roundBody : Stmt :=
  .ite (M (v 1 +' v 7) =' v 4)
    (.store (v 2 +' k 1 +' v 6) (v 5 *' M (v 0 +' v 7)) ;;
      .set 6 (v 6 +' k 1)) .skip

/-- Source, color array, output header, input length, desired color, sign. -/
def body : Stmt :=
  .set 6 (k 0) ;;
  .for 7 (v 3) roundBody ;;
  .store (v 2) (v 6) ;;
  .set 0 (v 6)

def time (n : ℕ) : ℕ := 100*n+100

def Inv (μ : ℕ → ℤ) (x : ℕ → ℤ) (color : ℕ → ℕ)
    (src colors dst n want : ℕ) (scale : ℤ) (j : ℕ) (σ : State) : Prop :=
  ∃ ν : ℕ → ℤ,
    σ = ⟨frame [src,colors,dst,n,want,scale,(items x color want scale j).length,j],ν⟩ ∧
    Seg ν (dst+1) (items x color want scale j) ∧ SameOutside μ ν dst (n+1)

variable {lim : Limits} {P : Program} {d : ℕ}

theorem meets {p src colors dst n want U : ℕ} {scale : ℤ} {μ : ℕ → ℤ}
    (hmain : P[p]? = some body) (x : ℕ → ℤ) (color : ℕ → ℕ)
    (hw : (lim.space : ℤ) ≤ lim.word) (h3 : (3 : ℤ) ≤ lim.word)
    (hsrc : src+n ≤ dst) (hcolors : colors+n ≤ dst) (hspace : dst+(n+1) ≤ lim.space)
    (hwant : want < 3) (hscale : |scale| ≤ 1) (hU : (U : ℤ) ≤ lim.word)
    (hread : ∀ i < n, μ (src+i) = x i)
    (hcolorRead : ∀ i < n, μ (colors+i) = (color i : ℤ))
    (hcolorLt : ∀ i < n, color i < 3) (hbound : ∀ i < n, |x i| ≤ (U : ℤ)) :
    Meets lim P p d [src,colors,dst,n,want,scale] μ (time n)
      (fun r ν => r = ((items x color want scale n).length : ℤ) ∧
        ν dst = ((items x color want scale n).length : ℤ) ∧
        Seg ν (dst+1) (items x color want scale n) ∧ SameOutside μ ν dst (n+1)) := by
  have hscaleBounds := abs_le.mp hscale
  have hnWord : (n : ℤ) ≤ lim.word :=
    (Int.ofNat_le.mpr (by omega : n ≤ lim.space)).trans hw
  apply Meets.of_body hmain
  unfold body time
  (focus
    (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
    refine Ends.setToThen (0 : ℕ) ?_ ?_ ?_
    on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] <;> first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega)))
    on_goal -1 => (focus
                    try have := Std.space_le (by assumption)
                    try have := Std.const_le (by assumption)
                    simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
    try with_unfolding_none refine Ends.skip ?_)
  (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
  refine Ends.pieceThen (Ends.for (lim := lim) (P := P) (d := d)
    (i := 7) (hi := v 3) (body := roundBody) (T := 100*n+50)
    (Q := Inv μ x color src colors dst n want scale n)
    (Inv μ x color src colors dst n want scale) n 80
    ?start ?round ?done ?bound (hT := by (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] <;> first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega))))) ?after
  case start =>
    exact ⟨μ,by simp [update_frame_setLocal],by simp,SameOutside.refl⟩
  case round =>
    rintro j _ hj _ ⟨ν,rfl,hseg,hkeep⟩
    have hlen := items_length_le x color want scale j
    have hcr : ν (colors+j) = (color j : ℤ) :=
      (hkeep _ (Or.inl (by omega))).trans (hcolorRead j hj)
    have hxr : ν (src+j) = x j :=
      (hkeep _ (Or.inl (by omega))).trans (hread j hj)
    have hx : |scale*x j| ≤ lim.word := by
      rw [abs_mul]
      exact ((mul_le_mul hscale (hbound j hj) (abs_nonneg _) (by norm_num)).trans
        (by simpa using hU))
    have hxb := abs_le.mp hx
    have hc := hcolorLt j hj
    unfold roundBody
    (focus
      (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
      refine Ends.iteIffThen (color j = want) (fun he => ?_) (fun hn => ?_) ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hcr] <;> first | omega | (ring_nf; omega)) | omega | (simp [hcr] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => (focus
                      try have := Std.space_le (by assumption)
                      try have := Std.const_le (by assumption)
                      simp [Limits.Addr, abs_le, -abs_mul, hcr] <;> omega)
      all_goals (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_))
    · have hs : items x color want scale (j+1) = items x color want scale j ++ [scale*x j] := by
        rw [items_succ,if_pos he]
      have hslen : (items x color want scale (j+1)).length =
          (items x color want scale j).length+1 := by simp [hs]
      (focus
        (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
        refine Ends.storeToThen (dst+1+(items x color want scale j).length) (scale*x j) ?_ ?_ ?_
        on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hxr] <;> first | omega | (ring_nf; omega)) | omega | (simp [hxr] <;> first | omega | (ring_nf; omega)))
        on_goal -1 => (focus
                        try have := Std.space_le (by assumption)
                        try have := Std.const_le (by assumption)
                        simp [Limits.Addr, abs_le, -abs_mul, hxr] <;> omega)
        try with_unfolding_none refine Ends.skip ?_)
      (focus
        (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
        refine Ends.setToThen ((items x color want scale (j+1)).length : ℕ) ?_ ?_ ?_
        on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hslen] <;> first | omega | (ring_nf; omega)) | omega | (simp [hslen] <;> first | omega | (ring_nf; omega)))
        on_goal -1 => (focus
                        try have := Std.space_le (by assumption)
                        try have := Std.const_le (by assumption)
                        simp [Limits.Addr, abs_le, -abs_mul, hslen] <;> omega)
        try with_unfolding_none refine Ends.skip ?_)
      refine ⟨by simp,Function.update ν (dst+1+(items x color want scale j).length) (scale*x j),
        by simp [update_frame_setLocal],?_,?_⟩
      · rw [hs]
        exact hseg.snoc (scale*x j)
      · exact hkeep.update ⟨by omega,by omega⟩ _
    · have hs : items x color want scale (j+1) = items x color want scale j := by
        rw [items_succ,if_neg hn,List.append_nil]
      with_unfolding_none refine Ends.skip ?_
      exact ⟨by simp,ν,by simp [update_frame_setLocal,hs],by simpa [hs] using hseg,hkeep⟩
  case done =>
    intro σ _ h
    exact h
  case bound =>
    rintro j _ hj _ ⟨ν,rfl,_,_⟩
    (focus
      try have := Std.space_le (by assumption)
      try have := Std.const_le (by assumption)
      simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
  case after =>
    rintro _ ⟨ν,rfl,hseg,hkeep⟩
    have hlen := items_length_le x color want scale n
    (focus
      (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
      refine Ends.storeToThen (dst) ((items x color want scale n).length : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] <;> first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => (focus
                      try have := Std.space_le (by assumption)
                      try have := Std.const_le (by assumption)
                      simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
    (focus
      (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
      refine Ends.setToThen ((items x color want scale n).length : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] <;> first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => (focus
                      try have := Std.space_le (by assumption)
                      try have := Std.const_le (by assumption)
                      simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
    exact ⟨by simp,by simp,hseg.update_out (Or.inl (by omega)) _,
      hkeep.update ⟨by omega,by omega⟩ _⟩

def program : Program := [body]

theorem program_meets {src colors dst n want U : ℕ} {scale : ℤ} {μ : ℕ → ℤ}
    (x : ℕ → ℤ) (color : ℕ → ℕ)
    (hw : (lim.space : ℤ) ≤ lim.word) (h3 : (3 : ℤ) ≤ lim.word)
    (hsrc : src+n ≤ dst) (hcolors : colors+n ≤ dst) (hspace : dst+(n+1) ≤ lim.space)
    (hwant : want < 3) (hscale : |scale| ≤ 1) (hU : (U : ℤ) ≤ lim.word)
    (hread : ∀ i < n, μ (src+i) = x i)
    (hcolorRead : ∀ i < n, μ (colors+i) = (color i : ℤ))
    (hcolorLt : ∀ i < n, color i < 3) (hbound : ∀ i < n, |x i| ≤ (U : ℤ)) :
    Meets lim program 0 d [src,colors,dst,n,want,scale] μ (time n)
      (fun r ν => r = ((items x color want scale n).length : ℤ) ∧
        ν dst = ((items x color want scale n).length : ℤ) ∧
        Seg ν (dst+1) (items x color want scale n) ∧ SameOutside μ ν dst (n+1)) :=
  meets rfl x color hw h3 hsrc hcolors hspace hwant hscale hU hread hcolorRead hcolorLt hbound

end ThreeSum.LightClassFilter
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/


