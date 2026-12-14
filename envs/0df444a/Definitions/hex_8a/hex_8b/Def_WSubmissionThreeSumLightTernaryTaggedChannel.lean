-- Prove2me | Definitions.hex_8a.hex_8b.Def_WSubmissionThreeSumLightTernaryTaggedChannel
-- name    : WSubmissionThreeSumLightTernaryTaggedChannel
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-14T08:53:32.913084+00:00
-- url     : https://prove2.me/theorems/8a8b5b60-709e-5848-8a56-fa8a3c4c9fdc
-- title:
--   W module Submission.ThreeSum.LightTernaryTaggedChannel
-- statement:
--   Deterministic integer 3SUM in O(n^1.9202794081847461) word-RAM time: a single word-RAM program decides 3SUM on every instance, and for every kappa its running time is O(n^r) with r = 19202794081847461/10^16 on inputs of polynomial magnitude, for all sufficiently large word sizes. The internal threshold is 1920279408184742288378697551909589122/10^36, strictly below the stated rational. mvp593/math 3sum.
-- source:
--   mvp593/math 3sum/publish (Apache-2.0; Wang Jiong-han weighted cache, c0ldzy17/floration ternary construction, Wharton/Bojnal; benchmark Alman-Vassilevska Williams via Anthropic). Lean v4.33.1 native. Internal exponent 1920279408184742288378697551909589122/10^36; mission specialization at 19202794081847461/10^16 by norm_num.

import Definitions.hex_68.hex_88.Def_WSubmissionThreeSumTernarySignedLayout
import Definitions.hex_2a.hex_35.Def_WSubmissionThreeSumLightTernaryProductChannel
import Definitions.hex_6a.hex_7b.Def_WSubmissionThreeSumApspLangRegions
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

/-! Logical original digit/tag channel coordinates become actual row offsets. -/
namespace ThreeSum.LightTernaryTaggedChannel
open Light TernarySignedLayout

def offsetBody : Stmt := .ite (v 0 <' v 1)
  (.set 0 (v 1 -' k 1 -' v 0)) (.set 0 (v 0))

variable {lim : Limits} {P : Program} {d : ℕ}

theorem offset_meets {p J i : ℕ} (hmain : P[p]?=some offsetBody) (μ : ℕ→ℤ)
    (hi : i<J+2) (hword : ((J+3 : ℕ) : ℤ)≤lim.word) :
    Meets lim P p d [i,J] μ 20
      (fun r ν => r=(offset J i : ℤ) ∧ ν=μ) := by
  apply Meets.of_body hmain
  unfold offsetBody
  (focus
    (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
    refine Ends.iteIffThen ((i : ℤ)<(J : ℤ)) (fun hlt => ?_) (fun hge => ?_) ?_ ?_
    on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] <;> first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega)))
    on_goal -1 => (focus
                    try have := Std.space_le (by assumption)
                    try have := Std.const_le (by assumption)
                    simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
    all_goals (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_))
  · have h : i<J := by exact_mod_cast hlt
    have he : (J : ℤ)-1-(i : ℤ)=((J-1-i : ℕ) : ℤ) := by omega
    (focus
      (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
      refine Ends.setToThen (J-1-i : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, he] <;> first | omega | (ring_nf; omega)) | omega | (simp [he] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => (focus
                      try have := Std.space_le (by assumption)
                      try have := Std.const_le (by assumption)
                      simp [Limits.Addr, abs_le, -abs_mul, he] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
    exact ⟨by simp [offset,h],rfl⟩
  · have h : ¬i<J := by exact_mod_cast hge
    (focus
      (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
      refine Ends.setToThen (i : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] <;> first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => (focus
                      try have := Std.space_le (by assumption)
                      try have := Std.const_le (by assumption)
                      simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
    exact ⟨by simp [offset,h],rfl⟩

def body (pOffset pProduct : ℕ) : Stmt :=
  .call pOffset [v 3,v 2] 6 ;;
  .call pOffset [v 4,v 2] 7 ;;
  .call pProduct [v 0,v 1,v 2 +' k 2,v 6,v 7,v 5] 0

def time (n : ℕ) : ℕ := LightTernaryProductChannel.time n+120

theorem meets {pMain pOffset pProduct src n J a b dst U : ℕ}
    (hmain : P[pMain]?=some (body pOffset pProduct))
    (hoffset : P[pOffset]?=some offsetBody)
    (hproduct : P[pProduct]?=some LightTernaryProductChannel.body)
    (μ : ℕ→ℤ) (F : ℕ→ℕ→ℤ)
    (hw : (lim.space : ℤ)≤lim.word) (hd : d<lim.depth)
    (ha : a<J+2) (hb : b<J+2)
    (hsrc : src+n*(J+2)≤dst) (hdst : dst+n≤lim.space)
    (hread : ∀ i<n, ∀ j<J+2, μ (src+i*(J+2)+offset J j)=F i j)
    (hf : ∀ i<n, ∀ j<J+2, |F i j|≤(U : ℤ))
    (hword : ((U : ℤ)+1)^2≤lim.word)
    (hindex : ((J+3 : ℕ) : ℤ)≤lim.word) :
    Meets lim P pMain d [src,n,J,a,b,dst] μ (time n)
      (fun _ ν => (∀ i<n, ν (dst+i)=F i a*F i b) ∧ SameOutside μ ν dst n) := by
  let G : ℕ→ℕ→ℤ := fun i j => F i (offset J j)
  have hr : ∀ i<n, ∀ j<J+2, μ (src+i*(J+2)+j)=G i j := by
    intro i hi j hj
    have hh := hread i hi (offset J j) (offset_lt hj)
    rwa [offset_involutive hj] at hh
  have hg : ∀ i<n, ∀ j<J+2, |G i j|≤(U : ℤ) := by
    intro i hi j hj
    exact hf i hi (offset J j) (offset_lt hj)
  apply Meets.of_body hmain
  unfold body time
  (focus
    (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
    first | refine Ends.callToThen (offset_meets (d := d+1) hoffset μ ha hindex _ (by omega)) ?_ ?_ ?_ ?_ | refine Ends.callToThen (offset_meets (d := d+1) hoffset μ ha hindex) ?_ ?_ ?_ ?_
    on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, LightTernaryProductChannel.time] <;> first | omega | (ring_nf; omega)) | omega | (simp [LightTernaryProductChannel.time] <;> first | omega | (ring_nf; omega)))
    on_goal -1 => omega
    on_goal -1 => (focus
                    try have := Std.space_le (by assumption)
                    try have := Std.const_le (by assumption)
                    simp [Limits.Addr, abs_le, -abs_mul, LightTernaryProductChannel.time] <;> omega)
    on_goal -1 => (rintro ra ν ⟨hra,hma⟩ <;> try with_unfolding_none refine Ends.skip ?_))
  subst ν
  (focus
    (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
    first | refine Ends.callToThen (offset_meets (d := d+1) hoffset μ hb hindex _ (by omega)) ?_ ?_ ?_ ?_ | refine Ends.callToThen (offset_meets (d := d+1) hoffset μ hb hindex) ?_ ?_ ?_ ?_
    on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, LightTernaryProductChannel.time] <;> first | omega | (ring_nf; omega)) | omega | (simp [LightTernaryProductChannel.time] <;> first | omega | (ring_nf; omega)))
    on_goal -1 => omega
    on_goal -1 => (focus
                    try have := Std.space_le (by assumption)
                    try have := Std.const_le (by assumption)
                    simp [Limits.Addr, abs_le, -abs_mul, LightTernaryProductChannel.time] <;> omega)
    on_goal -1 => (rintro rb ν ⟨hrb,hmb⟩ <;> try with_unfolding_none refine Ends.skip ?_))
  subst ν
  (focus
    (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
    first | refine Ends.callToThen (LightTernaryProductChannel.meets (d := d+1) (a := offset J a) (b := offset J b) (width := J+2) hproduct μ G hw (offset_lt ha) (offset_lt hb) hsrc hdst hr hg hword _ (by omega)) ?_ ?_ ?_ ?_ | refine Ends.callToThen (LightTernaryProductChannel.meets (d := d+1) (a := offset J a) (b := offset J b) (width := J+2) hproduct μ G hw (offset_lt ha) (offset_lt hb) hsrc hdst hr hg hword) ?_ ?_ ?_ ?_
    on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hra,hrb,LightTernaryProductChannel.time] <;> first | omega | (ring_nf; omega)) | omega | (simp [hra,hrb,LightTernaryProductChannel.time] <;> first | omega | (ring_nf; omega)))
    on_goal -1 => omega
    on_goal -1 => (focus
                    try have := Std.space_le (by assumption)
                    try have := Std.const_le (by assumption)
                    simp [Limits.Addr, abs_le, -abs_mul, hra,hrb,LightTernaryProductChannel.time] <;> omega)
    on_goal -1 => (rintro r ξ ⟨hweights,hkeep⟩ <;> try with_unfolding_none refine Ends.skip ?_))
  refine ⟨?_,hkeep⟩
  intro i hi
  have hh := hweights i hi
  simpa only [G,offset_involutive ha,offset_involutive hb] using hh

def program : Program := [body 1 2,offsetBody,LightTernaryProductChannel.body]

end ThreeSum.LightTernaryTaggedChannel
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/


