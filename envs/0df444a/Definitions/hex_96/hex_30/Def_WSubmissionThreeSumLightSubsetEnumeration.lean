-- Prove2me | Definitions.hex_96.hex_30.Def_WSubmissionThreeSumLightSubsetEnumeration
-- name    : WSubmissionThreeSumLightSubsetEnumeration
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-14T08:32:28.74725+00:00
-- url     : https://prove2.me/theorems/963001d6-70fc-554b-aadd-158eccf7b17f
-- title:
--   W module Submission.ThreeSum.LightSubsetEnumeration
-- statement:
--   Deterministic integer 3SUM in O(n^1.9202794081847461) word-RAM time: a single word-RAM program decides 3SUM on every instance, and for every kappa its running time is O(n^r) with r = 19202794081847461/10^16 on inputs of polynomial magnitude, for all sufficiently large word sizes. The internal threshold is 1920279408184742288378697551909589122/10^36, strictly below the stated rational. mvp593/math 3sum.
-- source:
--   mvp593/math 3sum/publish (Apache-2.0; Wang Jiong-han weighted cache, c0ldzy17/floration ternary construction, Wharton/Bojnal; benchmark Alman-Vassilevska Williams via Anthropic). Lean v4.33.1 native. Internal exponent 1920279408184742288378697551909589122/10^36; mission specialization at 19202794081847461/10^16 by norm_num.

import Definitions.hex_53.hex_1b.Def_WSubmissionThreeSumLightSubsetAddress
import Definitions.hex_6a.hex_7b.Def_WSubmissionThreeSumApspLangRegions
import Definitions.hex_d9.hex_25.Def_WSubmissionThreeSumSubsetAddress
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

/-!
# Output-sensitive subset-layer enumeration in the benchmark language

The recursive routine writes into consecutive output cells. Empty layers
return immediately; a zero-cardinality layer emits one mask. The two
recursive children share the output buffer and write adjacent, disjoint
segments. No ambient Boolean cube is scanned and no output list is copied.
-/

namespace ThreeSum.LightSubsetEnumeration

open Light ThreeSum.SubsetAddress ThreeSum.LightSubsetAddress

variable {lim : Limits} {P : Program}

def output (L k pref : ℕ) : List ℤ :=
  (enumerateLayer L k).map (fun m => ((pref+m : ℕ) : ℤ))

@[simp] theorem output_length (L k pref : ℕ) :
    (output L k pref).length = L.choose k := by
  simp [output,enumerateLayer_length]

@[simp] theorem output_zero (L pref : ℕ) : output L 0 pref = [pref] := by
  simp [output,enumerateLayer]

theorem output_empty {L k : ℕ} (hk : L < k) (pref : ℕ) : output L k pref = [] := by
  apply List.eq_nil_of_length_eq_zero
  rw [output_length,Nat.choose_eq_zero_of_lt hk]

theorem output_succ {L k : ℕ} (hk : k+1 ≤ L+1) (pref : ℕ) :
    output (L+1) (k+1) pref =
      output L (k+1) pref ++ output L k (pref+2^L) := by
  simp [output,enumerateLayer,hk,List.map_append,List.map_map,Function.comp_def,Nat.add_assoc]

/-- Arguments: remaining width, cardinality, pref, output base, powers base.
The pref contains the already selected high bits. -/
def body (pSelf : ℕ) : Stmt :=
  .ite (v 1 <' k 1)
    (.store (v 3) (v 2) ;; .set 0 (k 1))
    (.ite (v 0 <' v 1)
      (.set 0 (k 0))
      (.set 5 (v 0 -' k 1) ;;
        .call pSelf [v 5,v 1,v 2,v 3,v 4] 6 ;;
        .call pSelf [v 5,v 1 -' k 1,v 2 +' M (v 4 +' v 5),v 3 +' v 6,v 4] 7 ;;
        .set 0 (v 6 +' v 7)))

def time (L k : ℕ) : ℕ := 150*enumerationWork L k

theorem work_pos (L k : ℕ) : 1 ≤ enumerationWork L k := by
  cases L with
  | zero => cases k <;> simp [enumerationWork]
  | succ L =>
    cases k with
    | zero => simp [enumerationWork]
    | succ k =>
      simp only [enumerationWork]
      split <;> omega

theorem time_bound (L k : ℕ) :
    time L k ≤ 150*((4*L+1)*L.choose k+1) := by
  exact Nat.mul_le_mul_left 150 (enumerationWork_bound L k)

theorem meets {pEnum W powers : ℕ}
    (hprog : P[pEnum]? = some (body pEnum))
    (hw : (lim.space : ℤ) ≤ lim.word)
    (hspace : powers+(W+1) ≤ lim.space)
    (hword : ((2^(W+1) : ℕ) : ℤ) ≤ lim.word) :
    ∀ L k pref dst : ℕ, ∀ μ : ℕ → ℤ,
      L ≤ W → k ≤ W+1 → pref+2^L ≤ 2^W →
      dst+L.choose k ≤ powers → Powers μ powers W →
      ∀ d, d+L ≤ lim.depth →
      Meets lim P pEnum d [L,k,pref,dst,powers] μ (time L k)
        (fun r μ' => r = (L.choose k : ℤ) ∧
          Seg μ' dst (output L k pref) ∧ SameOutside μ μ' dst (L.choose k)) := by
  have hpowWord : ((2^W : ℕ) : ℤ) ≤ lim.word := by
    have hn : (2^W : ℕ) ≤ 2^(W+1) := Nat.pow_le_pow_right (by decide) (by omega)
    have hz : ((2^W : ℕ) : ℤ) ≤ ((2^(W+1) : ℕ) : ℤ) := by exact_mod_cast hn
    exact hz.trans hword
  intro L
  induction L with
  | zero =>
    intro k pref dst μ hL hk hprefix hdst hpowers d hd
    have htime : 150 ≤ 150*enumerationWork 0 k := Nat.mul_le_mul_left 150 (work_pos 0 k)
    have hprefNat : pref ≤ 2^W := (Nat.le_add_right _ _).trans hprefix
    have hprefZ : (pref : ℤ) ≤ lim.word := by
      have hz : (pref : ℤ) ≤ ((2^W : ℕ) : ℤ) := by exact_mod_cast hprefNat
      exact hz.trans hpowWord
    cases k with
    | zero =>
      have hdspace : dst+1 ≤ lim.space := by simpa using hdst.trans (by omega)
      apply Meets.of_body hprog
      unfold body time
      refine Ends.iteLast (fun _ => ?_) (fun h => False.elim (by simpa using h))
      (focus
        (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
        refine Ends.storeToThen (dst) (pref : ℕ) ?_ ?_ ?_
        on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, enumerationWork] <;> first | omega | (ring_nf; omega)) | omega | (simp [enumerationWork] <;> first | omega | (ring_nf; omega)))
        on_goal -1 => (focus
                        try have := Std.space_le (by assumption)
                        try have := Std.const_le (by assumption)
                        simp [Limits.Addr, abs_le, -abs_mul, enumerationWork] <;> omega)
        try with_unfolding_none refine Ends.skip ?_)
      (focus
        (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
        refine Ends.setToThen (1 : ℕ) ?_ ?_ ?_
        on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, enumerationWork] <;> first | omega | (ring_nf; omega)) | omega | (simp [enumerationWork] <;> first | omega | (ring_nf; omega)))
        on_goal -1 => (focus
                        try have := Std.space_le (by assumption)
                        try have := Std.const_le (by assumption)
                        simp [Limits.Addr, abs_le, -abs_mul, enumerationWork] <;> omega)
        try with_unfolding_none refine Ends.skip ?_)
      refine ⟨rfl,?_,?_⟩
      · simp [output_zero,seg_cons]
      · intro a ha
        simp only [Nat.choose_zero_right] at ha
        change Function.update μ dst (pref : ℤ) a = _
        exact Function.update_of_ne (by omega) _ _
    | succ k =>
      apply Meets.of_body hprog
      unfold body time
      refine Ends.iteLast (fun h => False.elim (by simp at h <;> omega)) (fun _ => ?_)
      refine Ends.iteLast (fun _ => ?_) (fun h => False.elim (by simpa using h))
      (focus
        (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
        refine Ends.setToThen (0 : ℕ) ?_ ?_ ?_
        on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, enumerationWork] <;> first | omega | (ring_nf; omega)) | omega | (simp [enumerationWork] <;> first | omega | (ring_nf; omega)))
        on_goal -1 => (focus
                        try have := Std.space_le (by assumption)
                        try have := Std.const_le (by assumption)
                        simp [Limits.Addr, abs_le, -abs_mul, enumerationWork] <;> omega)
        try with_unfolding_none refine Ends.skip ?_)
      refine ⟨by simp, ?_, SameOutside.refl⟩
      rw [output_empty (L := 0) (k := k+1) (by omega) pref]
      exact Seg.nil
  | succ L ih =>
    intro k pref dst μ hL hk hprefix hdst hpowers d hd
    have htime : 150 ≤ 150*enumerationWork (L+1) k :=
      Nat.mul_le_mul_left 150 (work_pos (L+1) k)
    have hLW : L ≤ W := by omega
    have hprefNat : pref ≤ 2^W := (Nat.le_add_right _ _).trans hprefix
    have hprefZ : (pref : ℤ) ≤ lim.word := by
      have hz : (pref : ℤ) ≤ ((2^W : ℕ) : ℤ) := by exact_mod_cast hprefNat
      exact hz.trans hpowWord
    cases k with
    | zero =>
      have hdspace : dst+1 ≤ lim.space := by simpa using hdst.trans (by omega)
      apply Meets.of_body hprog
      unfold body time
      refine Ends.iteLast (fun _ => ?_) (fun h => False.elim (by simpa using h))
      (focus
        (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
        refine Ends.storeToThen (dst) (pref : ℕ) ?_ ?_ ?_
        on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, enumerationWork] <;> first | omega | (ring_nf; omega)) | omega | (simp [enumerationWork] <;> first | omega | (ring_nf; omega)))
        on_goal -1 => (focus
                        try have := Std.space_le (by assumption)
                        try have := Std.const_le (by assumption)
                        simp [Limits.Addr, abs_le, -abs_mul, enumerationWork] <;> omega)
        try with_unfolding_none refine Ends.skip ?_)
      (focus
        (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
        refine Ends.setToThen (1 : ℕ) ?_ ?_ ?_
        on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, enumerationWork] <;> first | omega | (ring_nf; omega)) | omega | (simp [enumerationWork] <;> first | omega | (ring_nf; omega)))
        on_goal -1 => (focus
                        try have := Std.space_le (by assumption)
                        try have := Std.const_le (by assumption)
                        simp [Limits.Addr, abs_le, -abs_mul, enumerationWork] <;> omega)
        try with_unfolding_none refine Ends.skip ?_)
      refine ⟨by simp,?_,?_⟩
      · simp [output_zero,seg_cons]
      · intro a ha
        simp only [Nat.choose_zero_right] at ha
        change Function.update μ dst (pref : ℤ) a = _
        exact Function.update_of_ne (by omega) _ _
    | succ k =>
      apply Meets.of_body hprog
      unfold body time
      refine Ends.iteLast (fun h => False.elim (by simp at h <;> omega)) (fun _ => ?_)
      (focus
        (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
        refine Ends.iteIffThen (((L+1 : ℕ) : ℤ) < ((k+1 : ℕ) : ℤ)) (fun hemptyZ => ?_) (fun hfullZ => ?_) ?_ ?_
        on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] <;> first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega)))
        on_goal -1 => (focus
                        try have := Std.space_le (by assumption)
                        try have := Std.const_le (by assumption)
                        simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
        all_goals (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_))
      · have hempty : L+1 < k+1 := by exact_mod_cast hemptyZ
        have hnot : ¬ k+1 ≤ L+1 := by omega
        (focus
          (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
          refine Ends.setToThen (0 : ℕ) ?_ ?_ ?_
          on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, enumerationWork,hnot] <;> first | omega | (ring_nf; omega)) | omega | (simp [enumerationWork,hnot] <;> first | omega | (ring_nf; omega)))
          on_goal -1 => (focus
                          try have := Std.space_le (by assumption)
                          try have := Std.const_le (by assumption)
                          simp [Limits.Addr, abs_le, -abs_mul, enumerationWork,hnot] <;> omega)
          try with_unfolding_none refine Ends.skip ?_)
        refine ⟨by simp [Nat.choose_eq_zero_of_lt hempty], ?_, SameOutside.refl⟩
        rw [output_empty hempty pref]
        exact Seg.nil
      · have hfull : k+1 ≤ L+1 := by exact_mod_cast (le_of_not_gt hfullZ)
        have hchoose : (L+1).choose (k+1) = L.choose (k+1)+L.choose k := by
          rw [Nat.choose_succ_succ,Nat.add_comm]
        have hdst₀ : dst+L.choose (k+1) ≤ powers := by omega
        have hdst₁ : dst+L.choose (k+1)+L.choose k ≤ powers := by omega
        have hprefix₀ : pref+2^L ≤ 2^W := by
          have he : 2^(L+1)=2^L+2^L := by rw [pow_succ]; omega
          omega
        have hprefix₁ : pref+2^L+2^L ≤ 2^W := by
          have he : 2^(L+1)=2^L+2^L := by rw [pow_succ]; omega
          omega
        (focus
          (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
          refine Ends.setToThen (L : ℕ) ?_ ?_ ?_
          on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, enumerationWork,hfull] <;> first | omega | (ring_nf; omega)) | omega | (simp [enumerationWork,hfull] <;> first | omega | (ring_nf; omega)))
          on_goal -1 => (focus
                          try have := Std.space_le (by assumption)
                          try have := Std.const_le (by assumption)
                          simp [Limits.Addr, abs_le, -abs_mul, enumerationWork,hfull] <;> omega)
          try with_unfolding_none refine Ends.skip ?_)
        have hchild₀ := ih (k+1) pref dst μ hLW hk hprefix₀ hdst₀ hpowers (d+1) (by omega)
        (focus
          (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
          first | refine Ends.callToThen (hchild₀ _ (by omega)) ?_ ?_ ?_ ?_ | refine Ends.callToThen (hchild₀) ?_ ?_ ?_ ?_
          on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, time,enumerationWork,hfull] <;> first | omega | (ring_nf; omega)) | omega | (simp [time,enumerationWork,hfull] <;> first | omega | (ring_nf; omega)))
          on_goal -1 => omega
          on_goal -1 => (focus
                          try have := Std.space_le (by assumption)
                          try have := Std.const_le (by assumption)
                          simp [Limits.Addr, abs_le, -abs_mul, time,enumerationWork,hfull] <;> omega)
          on_goal -1 => (rintro n₀ μ₁ ⟨hn₀,hseg₀,hsame₀⟩ <;> try with_unfolding_none refine Ends.skip ?_))
        have hpowers₁ : Powers μ₁ powers W := by
          intro i hi
          rw [hsame₀ (powers+i) (Or.inr (by omega))]
          exact hpowers i hi
        have hpowerRead := hpowers₁ L hLW
        have hargPrefix : (pref : ℤ)+μ₁ (powers+L) = ((pref+2^L : ℕ) : ℤ) := by
          rw [hpowerRead]
          push_cast
          rfl
        have hprefixArgBound : (pref : ℤ)+μ₁ (powers+L) ≤ lim.word := by
          rw [hargPrefix]
          have hb : pref+2^L ≤ 2^W := by omega
          have hz : ((pref+2^L : ℕ) : ℤ) ≤ ((2^W : ℕ) : ℤ) := by exact_mod_cast hb
          exact hz.trans hpowWord
        have hreadNonneg : (0 : ℤ) ≤ μ₁ (powers+L) := by
          rw [hpowerRead]
          exact Int.natCast_nonneg _
        have hpowerEqInt : (2 : ℤ)^L = μ₁ (powers+L) := by
          simpa using hpowerRead.symm
        have hpowerIntNonneg : (0 : ℤ) ≤ (2 : ℤ)^L := by positivity
        have hprefixIntBound : (pref : ℤ)+(2 : ℤ)^L ≤ lim.word := by
          rw [hpowerEqInt]
          exact hprefixArgBound
        have hchild₁ := ih k (pref+2^L) (dst+L.choose (k+1)) μ₁
          hLW (by omega) hprefix₁ hdst₁ hpowers₁ (d+1) (by omega)
        (focus
          (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
          first | refine Ends.callToThen (hchild₁ _ (by omega)) ?_ ?_ ?_ ?_ | refine Ends.callToThen (hchild₁) ?_ ?_ ?_ ?_
          on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, time,enumerationWork,hfull,hn₀,hargPrefix] <;> first | omega | (ring_nf; omega)) | omega | (simp [time,enumerationWork,hfull,hn₀,hargPrefix] <;> first | omega | (ring_nf; omega)))
          on_goal -1 => omega
          on_goal -1 => (focus
                          try have := Std.space_le (by assumption)
                          try have := Std.const_le (by assumption)
                          simp [Limits.Addr, abs_le, -abs_mul, time,enumerationWork,hfull,hn₀,hargPrefix] <;> omega)
          on_goal -1 => (rintro n₁ μ₂ ⟨hn₁,hseg₁,hsame₁⟩ <;> try with_unfolding_none refine Ends.skip ?_))
        have htotalBound : ((L.choose (k+1)+L.choose k : ℕ) : ℤ) ≤ lim.word := by
          have hn : L.choose (k+1)+L.choose k ≤ lim.space := by omega
          have hz : ((L.choose (k+1)+L.choose k : ℕ) : ℤ) ≤ (lim.space : ℤ) := by
            exact_mod_cast hn
          exact hz.trans hw
        have hseg₀' : Seg μ₂ dst (output L (k+1) pref) :=
          hseg₀.of_sameOutside hsame₁ (Or.inl (by simp))
        (focus
          (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
          refine Ends.setToThen (L.choose (k+1)+L.choose k : ℕ) ?_ ?_ ?_
          on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, time,enumerationWork,hfull,hn₀,hn₁] <;> first | omega | (ring_nf; omega)) | omega | (simp [time,enumerationWork,hfull,hn₀,hn₁] <;> first | omega | (ring_nf; omega)))
          on_goal -1 => (focus
                          try have := Std.space_le (by assumption)
                          try have := Std.const_le (by assumption)
                          simp [Limits.Addr, abs_le, -abs_mul, time,enumerationWork,hfull,hn₀,hn₁] <;> omega)
          try with_unfolding_none refine Ends.skip ?_)
        refine ⟨by simpa [hchoose],?_,?_⟩
        · rw [output_succ hfull,seg_append,output_length]
          exact ⟨hseg₀',hseg₁⟩
        · exact hsame₀.then hsame₁ (fun a ha => by
            rw [hchoose] at ha
            constructor <;> omega)

def program : Program := [body 0]

theorem program_meets {W powers L k pref dst d : ℕ} {μ : ℕ → ℤ}
    (hw : (lim.space : ℤ) ≤ lim.word)
    (hspace : powers+(W+1) ≤ lim.space)
    (hword : ((2^(W+1) : ℕ) : ℤ) ≤ lim.word)
    (hL : L ≤ W) (hk : k ≤ W+1) (hprefix : pref+2^L ≤ 2^W)
    (hdst : dst+L.choose k ≤ powers) (hpowers : Powers μ powers W)
    (hd : d+L ≤ lim.depth) :
    Meets lim program 0 d [L,k,pref,dst,powers] μ (time L k)
      (fun r μ' => r = (L.choose k : ℤ) ∧
        Seg μ' dst (output L k pref) ∧ SameOutside μ μ' dst (L.choose k)) :=
  meets rfl hw hspace hword L k pref dst μ hL hk hprefix hdst hpowers d hd

end ThreeSum.LightSubsetEnumeration
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/


