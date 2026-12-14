-- Prove2me | Definitions.hex_5a.hex_bc.Def_WSubmissionThreeSumLightMaskErase
-- name    : WSubmissionThreeSumLightMaskErase
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-14T07:26:59.195462+00:00
-- url     : https://prove2.me/theorems/5abc9ebb-9402-53b2-a2c0-27c67ec467ec
-- title:
--   W module Submission.ThreeSum.LightMaskErase
-- statement:
--   Deterministic integer 3SUM in O(n^1.9202794081847461) word-RAM time: a single word-RAM program decides 3SUM on every instance, and for every kappa its running time is O(n^r) with r = 19202794081847461/10^16 on inputs of polynomial magnitude, for all sufficiently large word sizes. The internal threshold is 1920279408184742288378697551909589122/10^36, strictly below the stated rational. mvp593/math 3sum.
-- source:
--   mvp593/math 3sum/publish (Apache-2.0; Wang Jiong-han weighted cache, c0ldzy17/floration ternary construction, Wharton/Bojnal; benchmark Alman-Vassilevska Williams via Anthropic). Lean v4.33.1 native. Internal exponent 1920279408184742288378697551909589122/10^36; mission specialization at 19202794081847461/10^16 by norm_num.

import Definitions.hex_c4.hex_59.Def_WSubmissionThreeSumMaskErase
import Definitions.hex_53.hex_1b.Def_WSubmissionThreeSumLightSubsetAddress
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

/-!
# Machine deletion of one mask coordinate

Each call decreases the remaining width. Powers of two are table reads;
there is no division, advice, or loop proportional to the mask value.
-/

namespace ThreeSum.LightMaskErase

open Light ThreeSum.MaskErase ThreeSum.LightSubsetAddress

variable {lim : Limits} {P : Program}

/-- Arguments are remaining width, coordinate, mask, original width, power
base. Local 5 retains the next bit index across the recursive call. -/
def body (pSelf : ℕ) : Stmt :=
  .ite (k 0 <' v 0)
    (.set 5 (v 0 -' k 1) ;;
      .ite (v 2 <' M (v 4 +' v 5))
        (.call pSelf [v 5,v 1,v 2,v 3,v 4] 0)
        (.ite (v 1 =' v 5)
          (.set 0 (v 2 -' M (v 4 +' v 5)))
          (.call pSelf [v 5,v 1,v 2 -' M (v 4 +' v 5),v 3,v 4] 0 ;;
            .set 0 (M (v 4 +' v 5) +' v 0))))
    (.set 0 (k 0))

def time (L : ℕ) : ℕ := 100*L+30

theorem meets {pErase W powers : ℕ} (hprog : P[pErase]? = some (body pErase))
    (μ : ℕ → ℤ) (hw : (lim.space : ℤ) ≤ lim.word)
    (hspace : powers+(W+1) ≤ lim.space)
    (hword : ((2^(W+1) : ℕ) : ℤ) ≤ lim.word)
    (hpowers : Powers μ powers W) :
    ∀ L a m : ℕ, L ≤ W → a ≤ W → m < 2^L →
      ∀ d, d+L ≤ lim.depth →
      Meets lim P pErase d [L,a,m,W,powers] μ (time L)
        (fun r μ' => r = (eraseMask L a m : ℤ) ∧ μ' = μ) := by
  have hpowW : ((2^W : ℕ) : ℤ) ≤ lim.word := by
    have h : (2^W : ℕ) ≤ 2^(W+1) := Nat.pow_le_pow_right (by decide) (by omega)
    exact (by exact_mod_cast h : ((2^W : ℕ) : ℤ) ≤ ((2^(W+1) : ℕ) : ℤ)).trans hword
  intro L
  induction L with
  | zero =>
    intro a m hL ha hm d hd
    apply Meets.of_body hprog
    unfold body time
    refine Ends.iteLast (fun h => False.elim (by simpa using h)) (fun _ => ?_)
    (focus
      (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
      refine Ends.setToThen (0 : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] <;> first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => (focus
                      try have := Std.space_le (by assumption)
                      try have := Std.const_le (by assumption)
                      simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
    exact ⟨rfl,rfl⟩
  | succ L ih =>
    intro a m hL ha hm d hd
    have hLW : L ≤ W := by omega
    have hpm := hpowers L hLW
    have hpow : (2^L : ℕ) ≤ 2^W := Nat.pow_le_pow_right (by decide) hLW
    have hpowZ : ((2^L : ℕ) : ℤ) ≤ lim.word := by
      exact (by exact_mod_cast hpow : ((2^L : ℕ) : ℤ) ≤ ((2^W : ℕ) : ℤ)).trans hpowW
    have hpowN : (0 : ℤ) ≤ μ (powers+L) := by rw [hpm]; exact Int.natCast_nonneg _
    have hmW : m < 2^W := hm.trans_le (Nat.pow_le_pow_right (by decide) hL)
    have hmZ : (m : ℤ) < ((2^W : ℕ) : ℤ) := by exact_mod_cast hmW
    simp only [Nat.cast_pow, Nat.cast_ofNat] at hpm hpowZ hmZ hpowW
    apply Meets.of_body hprog
    unfold body time
    refine Ends.iteLast (fun _ => ?_) (fun h => False.elim (by simpa using h))
    (focus
      (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
      refine Ends.setToThen (L : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] <;> first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => (focus
                      try have := Std.space_le (by assumption)
                      try have := Std.const_le (by assumption)
                      simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
    (focus
      (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
      refine Ends.iteIffThen ((m : ℤ) < μ (powers+L)) (fun hloZ => ?_) (fun hhiZ => ?_) ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, time] <;> first | omega | (ring_nf; omega)) | omega | (simp [time] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => (focus
                      try have := Std.space_le (by assumption)
                      try have := Std.const_le (by assumption)
                      simp [Limits.Addr, abs_le, -abs_mul, time] <;> omega)
      all_goals (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_))
    · have hlo : m < 2^L := by rw [hpm] at hloZ; exact_mod_cast hloZ
      have hchild := ih a m hLW ha hlo (d+1) (by omega)
      (focus
        (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
        first | refine Ends.callToThen (hchild _ (by omega)) ?_ ?_ ?_ ?_ | refine Ends.callToThen (hchild) ?_ ?_ ?_ ?_
        on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, time] <;> first | omega | (ring_nf; omega)) | omega | (simp [time] <;> first | omega | (ring_nf; omega)))
        on_goal -1 => omega
        on_goal -1 => (focus
                        try have := Std.space_le (by assumption)
                        try have := Std.const_le (by assumption)
                        simp [Limits.Addr, abs_le, -abs_mul, time] <;> omega)
        on_goal -1 => (rintro res μ₁ ⟨hr,hmem⟩ <;> try with_unfolding_none refine Ends.skip ?_))
      subst μ₁
      exact ⟨by simpa [eraseMask,hlo] using hr,rfl⟩
    · have hhi : ¬m < 2^L := by
        intro hh
        apply hhiZ
        rw [hpm]
        exact_mod_cast hh
      have hpLe : 2^L ≤ m := Nat.le_of_not_gt hhi
      have hpLeZ : ((2^L : ℕ) : ℤ) ≤ m := by exact_mod_cast hpLe
      have hrest : m-2^L < 2^L := by rw [pow_succ] at hm; omega
      have hsub : (m : ℤ)-((2^L : ℕ) : ℤ) = ((m-2^L : ℕ) : ℤ) := by omega
      simp only [Nat.cast_pow, Nat.cast_ofNat] at hpLeZ hsub
      (focus
        (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
        refine Ends.iteIffThen ((a : ℤ) = (L : ℤ)) (fun haZ => ?_) (fun hnaZ => ?_) ?_ ?_
        on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, time] <;> first | omega | (ring_nf; omega)) | omega | (simp [time] <;> first | omega | (ring_nf; omega)))
        on_goal -1 => (focus
                        try have := Std.space_le (by assumption)
                        try have := Std.const_le (by assumption)
                        simp [Limits.Addr, abs_le, -abs_mul, time] <;> omega)
        all_goals (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_))
      · have haL : a = L := by exact_mod_cast haZ
        (focus
          (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
          refine Ends.setToThen (m-2^L : ℕ) ?_ ?_ ?_
          on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hpm,hsub,time] <;> first | omega | (ring_nf; omega)) | omega | (simp [hpm,hsub,time] <;> first | omega | (ring_nf; omega)))
          on_goal -1 => (focus
                          try have := Std.space_le (by assumption)
                          try have := Std.const_le (by assumption)
                          simp [Limits.Addr, abs_le, -abs_mul, hpm,hsub,time] <;> omega)
          try with_unfolding_none refine Ends.skip ?_)
        exact ⟨by simp [eraseMask,hhi,haL],rfl⟩
      · have haL : a ≠ L := by exact_mod_cast hnaZ
        have hchild := ih a (m-2^L) hLW ha hrest (d+1) (by omega)
        have hb := eraseMask_le (a := a) hrest
        have hs : 2^L + eraseMask L a (m-2^L) ≤ m := by omega
        have hsZ : ((2^L : ℕ) : ℤ)+(eraseMask L a (m-2^L) : ℤ) ≤ m := by
          exact_mod_cast hs
        simp only [Nat.cast_pow, Nat.cast_ofNat] at hsZ
        have heNonneg : (0 : ℤ) ≤ eraseMask L a (m-2^L) := Int.natCast_nonneg _
        (focus
          (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
          first | refine Ends.callToThen (hchild _ (by omega)) ?_ ?_ ?_ ?_ | refine Ends.callToThen (hchild) ?_ ?_ ?_ ?_
          on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hpm,hsub,time] <;> first | omega | (ring_nf; omega)) | omega | (simp [hpm,hsub,time] <;> first | omega | (ring_nf; omega)))
          on_goal -1 => omega
          on_goal -1 => (focus
                          try have := Std.space_le (by assumption)
                          try have := Std.const_le (by assumption)
                          simp [Limits.Addr, abs_le, -abs_mul, hpm,hsub,time] <;> omega)
          on_goal -1 => (rintro res μ₁ ⟨hr,hmem⟩ <;> try with_unfolding_none refine Ends.skip ?_))
        subst μ₁
        (focus
          (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
          refine Ends.setToThen (2^L + eraseMask L a (m-2^L) : ℕ) ?_ ?_ ?_
          on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hpm,hr,time] <;> first | omega | (ring_nf; omega)) | omega | (simp [hpm,hr,time] <;> first | omega | (ring_nf; omega)))
          on_goal -1 => (focus
                          try have := Std.space_le (by assumption)
                          try have := Std.const_le (by assumption)
                          simp [Limits.Addr, abs_le, -abs_mul, hpm,hr,time] <;> omega)
          try with_unfolding_none refine Ends.skip ?_)
        exact ⟨by simp [eraseMask,hhi,haL],rfl⟩

def program : Program := [body 0]

theorem program_meets {μ : ℕ → ℤ} {L a m W powers d : ℕ}
    (hw : (lim.space : ℤ) ≤ lim.word) (hspace : powers+(W+1) ≤ lim.space)
    (hword : ((2^(W+1) : ℕ) : ℤ) ≤ lim.word) (hpowers : Powers μ powers W)
    (hL : L ≤ W) (ha : a ≤ W) (hm : m < 2^L) (hd : d+L ≤ lim.depth) :
    Meets lim program 0 d [L,a,m,W,powers] μ (time L)
      (fun r μ' => r = (eraseMask L a m : ℤ) ∧ μ' = μ) :=
  meets rfl μ hw hspace hword hpowers L a m hL ha hm d hd

end ThreeSum.LightMaskErase
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/


