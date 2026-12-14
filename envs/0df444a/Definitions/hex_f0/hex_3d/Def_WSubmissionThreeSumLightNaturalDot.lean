-- Prove2me | Definitions.hex_f0.hex_3d.Def_WSubmissionThreeSumLightNaturalDot
-- name    : WSubmissionThreeSumLightNaturalDot
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-14T07:16:47.777295+00:00
-- url     : https://prove2.me/theorems/f03d2b22-7e92-59ae-870e-36c01f024735
-- title:
--   W module Submission.ThreeSum.LightNaturalDot
-- statement:
--   Deterministic integer 3SUM in O(n^1.9202794081847461) word-RAM time: a single word-RAM program decides 3SUM on every instance, and for every kappa its running time is O(n^r) with r = 19202794081847461/10^16 on inputs of polynomial magnitude, for all sufficiently large word sizes. The internal threshold is 1920279408184742288378697551909589122/10^36, strictly below the stated rational. mvp593/math 3sum.
-- source:
--   mvp593/math 3sum/publish (Apache-2.0; Wang Jiong-han weighted cache, c0ldzy17/floration ternary construction, Wharton/Bojnal; benchmark Alman-Vassilevska Williams via Anthropic). Lean v4.33.1 native. Internal exponent 1920279408184742288378697551909589122/10^36; mission specialization at 19202794081847461/10^16 by norm_num.

import Definitions.hex_e1.hex_fb.Def_WSubmissionThreeSumLightBooleanDot
import Definitions.hex_bf.hex_d6.Def_WSubmissionThreeSumLightRadixDigit
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

namespace ThreeSum.LightNaturalDot
open Light Finset
open scoped BigOperators

abbrev dot := LightBooleanDot.dot
abbrev body := LightBooleanDot.body
abbrev loopBody := LightBooleanDot.loopBody
abbrev time := LightBooleanDot.time

theorem dot_le (f g : ℕ → ℕ) {n j U V : ℕ}
    (hf : ∀ i<n, f i≤U) (hg : ∀ i<n, g i≤V) (hj : j≤n) :
    dot f g j≤j*(U*V) := by
  unfold dot LightBooleanDot.dot
  calc
    ∑ i ∈ range j, f i*g i≤∑ _i ∈ range j, U*V := by
      apply sum_le_sum
      intro i hi
      have hin := (mem_range.mp hi).trans_le hj
      exact Nat.mul_le_mul (hf i hin) (hg i hin)
    _ = _ := by simp

variable {lim : Limits} {P : Program} {depth : ℕ}

theorem meets {proc srcA srcB n U V : ℕ} (hp : P[proc]?=some body)
    (μ : ℕ → ℤ) (f g : ℕ → ℕ)
    (hw : (lim.space : ℤ)≤lim.word)
    (hA : srcA+n≤lim.space) (hB : srcB+n≤lim.space)
    (hreadA : ∀ i<n, μ (srcA+i)=(f i : ℤ))
    (hreadB : ∀ i<n, μ (srcB+i)=(g i : ℤ))
    (hf : ∀ i<n, f i≤U) (hg : ∀ i<n, g i≤V)
    (hword : (((n+1)*(U+1)*(V+1)+10 : ℕ) : ℤ)≤lim.word) :
    Meets lim P proc depth [srcA,srcB,n] μ (time n)
      (fun r ν => r=(dot f g n : ℤ) ∧ ν=μ) := by
  have hprod : U*V≤(U+1)*(V+1) := Nat.mul_le_mul (by omega) (by omega)
  have hsum : n*(U*V)≤(n+1)*(U+1)*(V+1)+10 := by
    have hh := Nat.mul_le_mul (show n≤n+1 by omega) hprod
    simpa only [Nat.mul_assoc] using hh.trans (Nat.le_add_right _ 10)
  have hbudget (z : ℕ) (hz : z≤(n+1)*(U+1)*(V+1)+10) : (z : ℤ)≤lim.word :=
    (Int.ofNat_le.mpr hz).trans hword
  have hfit (j : ℕ) (hj : j≤n) : (dot f g j : ℤ)≤lim.word :=
    hbudget _ ((dot_le f g hf hg hj).trans ((Nat.mul_le_mul_right (U*V) hj).trans hsum))
  apply Meets.of_body hp
  unfold body LightBooleanDot.body time LightBooleanDot.time
  (focus
    (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
    refine Ends.setToThen (0 : ℕ) ?_ ?_ ?_
    on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] <;> first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega)))
    on_goal -1 => (focus
                    try have := Std.space_le (by assumption)
                    try have := Std.const_le (by assumption)
                    simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
    try with_unfolding_none refine Ends.skip ?_)
  refine Ends.pieceThen (Ends.for (T := 32*n+6)
    (Q := fun σ => σ=⟨frame [srcA,srcB,n,dot f g n,n],μ⟩)
    (fun j σ => σ=⟨frame [srcA,srcB,n,dot f g j,j],μ⟩)
    n 24 ?start ?round ?done ?bound (hT := by (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] <;> first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega))))) ?finish
  case start => simp [LightBooleanDot.dot_zero,update_frame_setLocal]
  case round =>
    rintro j _ hj _ rfl
    have ha := hreadA j hj
    have hb := hreadB j hj
    have hmul : f j*g j≤n*(U*V) := by
      exact (Nat.mul_le_mul (hf j hj) (hg j hj)).trans (Nat.le_mul_of_pos_left _ (by omega))
    have hmulWord : ((f j*g j : ℕ) : ℤ)≤lim.word := hbudget _ (hmul.trans hsum)
    have hs0 := hfit j (by omega)
    have hs1 := hfit (j+1) (by omega)
    have hsCast : (dot f g j : ℤ)+(f j : ℤ)*(g j : ℤ)=(dot f g (j+1) : ℤ) := by
      simp [LightBooleanDot.dot_succ]
    unfold LightBooleanDot.loopBody
    refine Ends.setLast ?_ (hs := by (focus
                                       try have := Std.space_le (by assumption)
                                       try have := Std.const_le (by assumption)
                                       simp [Limits.Addr, abs_le, -abs_mul, ha,hb,hsCast] <;> omega)) (hT := by (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] <;> first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega))))
    simp [ha,hb,hsCast,update_frame_setLocal]
  case done => intro σ hcounter hshape; exact hshape
  case bound => rintro j _ hj _ rfl; (focus
                                       try have := Std.space_le (by assumption)
                                       try have := Std.const_le (by assumption)
                                       simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
  case finish =>
    intro σ hshape
    rw [hshape]
    (focus
      (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
      refine Ends.setToThen (dot f g n : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] <;> first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => (focus
                      try have := Std.space_le (by assumption)
                      try have := Std.const_le (by assumption)
                      simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
    exact ⟨rfl,rfl⟩

def reducedBody (pDot pDigit : ℕ) : Stmt :=
  .call pDot [v 0,v 1,v 2] 4 ;; .call pDigit [v 4,k 1,v 3] 0

def reducedTime (n U V : ℕ) : ℕ := time n+40*(n*(U*V)+1)+200

theorem reduced_meets {proc pDot pDigit pDivide srcA srcB n p U V : ℕ}
    (hmain : P[proc]?=some (reducedBody pDot pDigit))
    (hdot : P[pDot]?=some body) (hdigit : P[pDigit]?=some (LightRadixDigit.body pDivide))
    (hdivide : P[pDivide]?=some LightSmallDivide.body)
    (μ : ℕ → ℤ) (f g : ℕ → ℕ) (hw : (lim.space : ℤ)≤lim.word)
    (hd : depth+1<lim.depth)
    (hA : srcA+n≤lim.space) (hB : srcB+n≤lim.space)
    (hreadA : ∀ i<n, μ (srcA+i)=(f i : ℤ))
    (hreadB : ∀ i<n, μ (srcB+i)=(g i : ℤ))
    (hf : ∀ i<n, f i≤U) (hg : ∀ i<n, g i≤V)
    (hword : ((20*((n+1)*(U+1)*(V+1)+p+10) : ℕ) : ℤ)≤lim.word) :
    Meets lim P proc depth [srcA,srcB,n,p] μ (reducedTime n U V)
      (fun z ν => z=(((dot f g n)%p : ℕ) : ℤ) ∧ ν=μ) := by
  have hdotBound := dot_le f g hf hg (j := n) le_rfl
  have htotal : n*(U*V)≤(n+1)*(U+1)*(V+1) := by
    simpa only [Nat.mul_assoc] using Nat.mul_le_mul (show n≤n+1 by omega)
      (Nat.mul_le_mul (show U≤U+1 by omega) (show V≤V+1 by omega))
  have hwordDot : (((n+1)*(U+1)*(V+1)+10 : ℕ) : ℤ)≤lim.word := by omega
  have hwordDigit : (LightRadixDigit.word (dot f g n) 1 p : ℤ)≤lim.word := by
    apply le_trans (Int.ofNat_le.mpr ?_) hword
    unfold LightRadixDigit.word
    omega
  have hvalue : (dot f g n : ℤ)≤lim.word := by unfold LightRadixDigit.word at hwordDigit; omega
  have hpWord : (p : ℤ)≤lim.word := by unfold LightRadixDigit.word at hwordDigit; omega
  have h1 : (1 : ℤ)≤lim.word := by omega
  have htime : LightRadixDigit.time (dot f g n)≤40*(n*(U*V)+1)+100 := by
    unfold LightRadixDigit.time
    omega
  apply Meets.of_body hmain
  unfold reducedBody reducedTime
  (focus
    (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
    first | refine Ends.callToThen (meets (depth := depth+1) hdot μ f g hw hA hB hreadA hreadB hf hg hwordDot _ (by omega)) ?_ ?_ ?_ ?_ | refine Ends.callToThen (meets (depth := depth+1) hdot μ f g hw hA hB hreadA hreadB hf hg hwordDot) ?_ ?_ ?_ ?_
    on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, time,LightBooleanDot.time] <;> first | omega | (ring_nf; omega)) | omega | (simp [time,LightBooleanDot.time] <;> first | omega | (ring_nf; omega)))
    on_goal -1 => omega
    on_goal -1 => (focus
                    try have := Std.space_le (by assumption)
                    try have := Std.const_le (by assumption)
                    simp [Limits.Addr, abs_le, -abs_mul, time,LightBooleanDot.time] <;> omega)
    on_goal -1 => (rintro z ν ⟨hz,hν⟩ <;> try with_unfolding_none refine Ends.skip ?_))
  subst ν
  subst z
  (focus
    (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
    first | refine Ends.callToThen (LightRadixDigit.meets (d := depth+1) hdigit hdivide μ hd hwordDigit _ (by omega)) ?_ ?_ ?_ ?_ | refine Ends.callToThen (LightRadixDigit.meets (d := depth+1) hdigit hdivide μ hd hwordDigit) ?_ ?_ ?_ ?_
    on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, LightRadixDigit.time] <;> first | omega | (ring_nf; omega)) | omega | (simp [LightRadixDigit.time] <;> first | omega | (ring_nf; omega)))
    on_goal -1 => omega
    on_goal -1 => (focus
                    try have := Std.space_le (by assumption)
                    try have := Std.const_le (by assumption)
                    simp [Limits.Addr, abs_le, -abs_mul, LightRadixDigit.time] <;> omega)
    on_goal -1 => (rintro z ν ⟨hz,hν⟩ <;> try with_unfolding_none refine Ends.skip ?_))
  subst ν
  subst z
  simp

end ThreeSum.LightNaturalDot
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/


