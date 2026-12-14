-- Prove2me | Definitions.hex_03.hex_36.Def_WSubmissionThreeSumLightMaskUnion
-- name    : WSubmissionThreeSumLightMaskUnion
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-14T14:43:33.554616+00:00
-- url     : https://prove2.me/theorems/0336001d-30e9-51ab-ac25-eda9f29fba0e
-- title:
--   W module Submission.ThreeSum.LightMaskUnion
-- statement:
--   Deterministic integer 3SUM in O(n^1.9202794081847461) word-RAM time: a single word-RAM program decides 3SUM on every instance, and for every kappa its running time is O(n^r) with r = 19202794081847461/10^16 on inputs of polynomial magnitude, for all sufficiently large word sizes. The internal threshold is 1920279408184742288378697551909589122/10^36, strictly below the stated rational. mvp593/math 3sum.
-- source:
--   mvp593/math 3sum/publish (Apache-2.0; Wang Jiong-han weighted cache, c0ldzy17/floration ternary construction, Wharton/Bojnal; benchmark Alman-Vassilevska Williams via Anthropic). Lean v4.33.1 native. Internal exponent 1920279408184742288378697551909589122/10^36; mission specialization at 19202794081847461/10^16 by norm_num.

import Definitions.hex_0d.hex_eb.Def_WSubmissionThreeSumMaskUnion
import Definitions.hex_5a.hex_bc.Def_WSubmissionThreeSumLightMaskErase
import Definitions.hex_e5.hex_c1.Def_WSubmissionThreeSumApspLangLibCopy
import Definitions.hex_8d.hex_b2.Def_WSubmissionThreeSumApspLangLibSeg
import Definitions.hex_53.hex_1b.Def_WSubmissionThreeSumLightSubsetAddress
import Definitions.hex_c4.hex_59.Def_WSubmissionThreeSumMaskErase
import Definitions.hex_d9.hex_25.Def_WSubmissionThreeSumSubsetAddress
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

/-!
# General mask union and its cardinality on the bounded-word machine

The program tests each coordinate using the checked bit-deletion routine.
It constructs its own powers table, adds each new bit once, and writes the
union cardinality to one output cell. It never visits an ambient cube.
-/

namespace ThreeSum.LightMaskUnion

open Light ThreeSum.SubsetAddress ThreeSum.MaskErase ThreeSum.LightSubsetAddress
open MaskUnion

variable {lim : Limits} {P : Program}

def roundBody (pErase : ℕ) : Stmt :=
  .call pErase [v 0,v 9,v 3,v 0,v 5] 10 ;;
  .call pErase [v 0,v 9,v 2,v 0,v 5] 11 ;;
  .ite (v 10 <' v 3)
    (.ite (v 11 <' v 2) .skip
      (.set 7 (v 7 +' k 1) ;; .set 8 (v 8 +' M (v 5 +' v 9))))
    .skip

/-- Width, first cardinality and mask, second mask, cardinality output,
power-table scratch. The return value is the union mask. -/
def body (pPowers pErase : ℕ) : Stmt :=
  .call pPowers [v 5,v 0 +' k 1,k 2] 6 ;;
  .set 7 (v 1) ;;
  .set 8 (v 2) ;;
  .for 9 (v 0) (roundBody pErase) ;;
  .store (v 4) (v 7) ;;
  .set 0 (v 8)

def time (W : ℕ) : ℕ :=
  powTableTime (W+1)+W*(2*LightMaskErase.time W+180)+200

def Inv {W : ℕ} (μ : ℕ → ℤ) (A B : Finset (Fin W))
    (dst work : ℕ) (powRet : ℤ) (j : ℕ) (σ : State) : Prop :=
  ∃ eB eA : ℤ,
    σ = ⟨frame [W,A.card,subsetMask A,subsetMask B,dst,work,powRet,
      (scanSet A B j).card,subsetMask (scanSet A B j),j,eB,eA],μ⟩

theorem meets {pMain pPowers pErase : ℕ}
    (hmain : P[pMain]? = some (body pPowers pErase))
    (hPowers : P[pPowers]? = some powTableBody)
    (hErase : P[pErase]? = some (LightMaskErase.body pErase))
    {μ : ℕ → ℤ} {W dst work d : ℕ} (A B : Finset (Fin W))
    (hw : (lim.space : ℤ) ≤ lim.word)
    (hdst : dst+1 ≤ work)
    (hspace : work+(W+1) ≤ lim.space)
    (hword : ((2^(W+1) : ℕ) : ℤ) ≤ lim.word)
    (hd : d+W+1 ≤ lim.depth) :
    Meets lim P pMain d [W,A.card,subsetMask A,subsetMask B,dst,work] μ (time W)
      (fun r μ' => r = (subsetMask (A ∪ B) : ℤ) ∧
        μ' dst = ((A ∪ B).card : ℤ) ∧ Powers μ' work W ∧
        KeptBut μ μ' work dst 1) := by
  have hbase : (2 : ℤ) ≤ lim.word := by
    have hh : (2^1 : ℕ) ≤ 2^(W+1) := Nat.pow_le_pow_right (by decide) (by omega)
    exact (by exact_mod_cast hh : (2 : ℤ) ≤ ((2^(W+1) : ℕ) : ℤ)).trans hword
  have hcard (S : Finset (Fin W)) : S.card ≤ W := by
    simpa using Finset.card_le_univ S
  have hmask (S : Finset (Fin W)) : (subsetMask S : ℤ) ≤ lim.word := by
    have hn := (Nat.le_of_lt (subsetMask_isMask S).1).trans
      (Nat.pow_le_pow_right (by decide : 1 ≤ (2 : ℕ)) (Nat.le_succ W))
    exact (by exact_mod_cast hn : (subsetMask S : ℤ) ≤ ((2^(W+1) : ℕ) : ℤ)).trans hword
  have hAcard := hcard A
  have hAmask := hmask A
  have hBmask := hmask B
  apply Meets.of_body hmain
  unfold body time
  have hp := powTable_meets (d := d+1) (μ := μ) (dst := work)
    (L := W+1) (b := 2) hPowers hw hspace (by
      intro i hi
      have hh : (2^i : ℕ) ≤ 2^(W+1) := Nat.pow_le_pow_right (by decide) hi
      exact (by exact_mod_cast hh : ((2^i : ℕ) : ℤ) ≤ ((2^(W+1) : ℕ) : ℤ)).trans hword)
  (focus
    (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
    first | refine Ends.callToThen (hp _ (by omega)) ?_ ?_ ?_ ?_ | refine Ends.callToThen (hp) ?_ ?_ ?_ ?_
    on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, powTableTime,LightMaskErase.time] <;> first | omega | (ring_nf; omega)) | omega | (simp [powTableTime,LightMaskErase.time] <;> first | omega | (ring_nf; omega)))
    on_goal -1 => omega
    on_goal -1 => (focus
                    try have := Std.space_le (by assumption)
                    try have := Std.const_le (by assumption)
                    simp [Limits.Addr, abs_le, -abs_mul, powTableTime,LightMaskErase.time] <;> omega)
    on_goal -1 => (rintro powRet μ₁ ⟨hpow,hkept⟩ <;> try with_unfolding_none refine Ends.skip ?_))
  have hpowers := powers_of_segment hpow
  (focus
    (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
    refine Ends.setToThen (A.card : ℕ) ?_ ?_ ?_
    on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, powTableTime,LightMaskErase.time] <;> first | omega | (ring_nf; omega)) | omega | (simp [powTableTime,LightMaskErase.time] <;> first | omega | (ring_nf; omega)))
    on_goal -1 => (focus
                    try have := Std.space_le (by assumption)
                    try have := Std.const_le (by assumption)
                    simp [Limits.Addr, abs_le, -abs_mul, powTableTime,LightMaskErase.time] <;> omega)
    try with_unfolding_none refine Ends.skip ?_)
  (focus
    (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
    refine Ends.setToThen (subsetMask A : ℕ) ?_ ?_ ?_
    on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, powTableTime,LightMaskErase.time] <;> first | omega | (ring_nf; omega)) | omega | (simp [powTableTime,LightMaskErase.time] <;> first | omega | (ring_nf; omega)))
    on_goal -1 => (focus
                    try have := Std.space_le (by assumption)
                    try have := Std.const_le (by assumption)
                    simp [Limits.Addr, abs_le, -abs_mul, powTableTime,LightMaskErase.time] <;> omega)
    try with_unfolding_none refine Ends.skip ?_)
  refine Ends.pieceThen (Ends.for
    (T := W*(2*LightMaskErase.time W+160)+20)
    (Q := Inv μ₁ A B dst work powRet W)
    (Inv μ₁ A B dst work powRet) W (2*LightMaskErase.time W+140)
    ?start ?round ?done ?bound (hT := by (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] <;> first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega))))) ?after
  case start =>
    refine ⟨0,0,?_⟩
    simp [update_frame_setLocal]
    change frame [(W : ℤ),A.card,subsetMask A,subsetMask B,dst,work,powRet,A.card,subsetMask A,0] =
      frame ([(W : ℤ),A.card,subsetMask A,subsetMask B,dst,work,powRet,A.card,subsetMask A,0] ++ [0,0])
    exact (frame_append_zeros _ 2).symm
  case round =>
    rintro j _ hj _ ⟨eB,eA,rfl⟩
    have hcurrentCard := hcard (scanSet A B j)
    have hcurrentMask := hmask (scanSet A B j)
    have hnextCard := hcard (scanSet A B (j+1))
    have hnextMask := hmask (scanSet A B (j+1))
    have hcB := LightMaskErase.meets hErase μ₁ hw hspace hword hpowers
      W j (subsetMask B) le_rfl (Nat.le_of_lt hj) (subsetMask_isMask B).1
      (d+1) (by omega)
    unfold roundBody
    (focus
      (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
      first | refine Ends.callToThen (hcB _ (by omega)) ?_ ?_ ?_ ?_ | refine Ends.callToThen (hcB) ?_ ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, LightMaskErase.time] <;> first | omega | (ring_nf; omega)) | omega | (simp [LightMaskErase.time] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => omega
      on_goal -1 => (focus
                      try have := Std.space_le (by assumption)
                      try have := Std.const_le (by assumption)
                      simp [Limits.Addr, abs_le, -abs_mul, LightMaskErase.time] <;> omega)
      on_goal -1 => (rintro erasedB μ₂ ⟨herasedB,hmemB⟩ <;> try with_unfolding_none refine Ends.skip ?_))
    subst μ₂
    have hcA := LightMaskErase.meets hErase μ₁ hw hspace hword hpowers
      W j (subsetMask A) le_rfl (Nat.le_of_lt hj) (subsetMask_isMask A).1
      (d+1) (by omega)
    (focus
      (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
      first | refine Ends.callToThen (hcA _ (by omega)) ?_ ?_ ?_ ?_ | refine Ends.callToThen (hcA) ?_ ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, LightMaskErase.time] <;> first | omega | (ring_nf; omega)) | omega | (simp [LightMaskErase.time] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => omega
      on_goal -1 => (focus
                      try have := Std.space_le (by assumption)
                      try have := Std.const_le (by assumption)
                      simp [Limits.Addr, abs_le, -abs_mul, LightMaskErase.time] <;> omega)
      on_goal -1 => (rintro erasedA μ₂ ⟨herasedA,hmemA⟩ <;> try with_unfolding_none refine Ends.skip ?_))
    subst μ₂
    (focus
      (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
      refine Ends.iteIffThen ((eraseMask W j (subsetMask B) : ℤ) < (subsetMask B : ℤ)) (fun hbitB => ?_) (fun hnbitB => ?_) ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, herasedB,LightMaskErase.time] <;> first | omega | (ring_nf; omega)) | omega | (simp [herasedB,LightMaskErase.time] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => (focus
                      try have := Std.space_le (by assumption)
                      try have := Std.const_le (by assumption)
                      simp [Limits.Addr, abs_le, -abs_mul, herasedB,LightMaskErase.time] <;> omega)
      all_goals (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_))
    · have hb : (⟨j,hj⟩ : Fin W) ∈ B :=
        (eraseMask_lt_iff B ⟨j,hj⟩).mp (by exact_mod_cast hbitB)
      (focus
        (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
        refine Ends.iteIffThen ((eraseMask W j (subsetMask A) : ℤ) < (subsetMask A : ℤ)) (fun hbitA => ?_) (fun hnbitA => ?_) ?_ ?_
        on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, herasedA,LightMaskErase.time] <;> first | omega | (ring_nf; omega)) | omega | (simp [herasedA,LightMaskErase.time] <;> first | omega | (ring_nf; omega)))
        on_goal -1 => (focus
                        try have := Std.space_le (by assumption)
                        try have := Std.const_le (by assumption)
                        simp [Limits.Addr, abs_le, -abs_mul, herasedA,LightMaskErase.time] <;> omega)
        all_goals (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_))
      · have ha : (⟨j,hj⟩ : Fin W) ∈ A :=
          (eraseMask_lt_iff A ⟨j,hj⟩).mp (by exact_mod_cast hbitA)
        have he := scanSet_succ_already A B hj hb ha
        apply Ends.skip
        exact ⟨by simp,erasedB,erasedA,by simp [update_frame_setLocal,he]⟩
      · have ha : (⟨j,hj⟩ : Fin W) ∉ A := by
          intro hh
          exact hnbitA (by exact_mod_cast (eraseMask_lt_iff A ⟨j,hj⟩).mpr hh)
        have hc := scanSet_card_succ_new A B hj hb ha
        have hm := scanSet_mask_succ_new A B hj hb ha
        have hread := hpowers j (Nat.le_of_lt hj)
        have hsum : (subsetMask (scanSet A B j) : ℤ)+μ₁ (work+j) =
            (subsetMask (scanSet A B (j+1)) : ℤ) := by
          rw [hread,hm]
          simp only [Nat.cast_add]
        (focus
          (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
          refine Ends.setToThen ((scanSet A B (j+1)).card : ℕ) ?_ ?_ ?_
          on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hc,LightMaskErase.time] <;> first | omega | (ring_nf; omega)) | omega | (simp [hc,LightMaskErase.time] <;> first | omega | (ring_nf; omega)))
          on_goal -1 => (focus
                          try have := Std.space_le (by assumption)
                          try have := Std.const_le (by assumption)
                          simp [Limits.Addr, abs_le, -abs_mul, hc,LightMaskErase.time] <;> omega)
          try with_unfolding_none refine Ends.skip ?_)
        (focus
          (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
          refine Ends.setToThen (subsetMask (scanSet A B (j+1)) : ℕ) ?_ ?_ ?_
          on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hsum,LightMaskErase.time] <;> first | omega | (ring_nf; omega)) | omega | (simp [hsum,LightMaskErase.time] <;> first | omega | (ring_nf; omega)))
          on_goal -1 => (focus
                          try have := Std.space_le (by assumption)
                          try have := Std.const_le (by assumption)
                          simp [Limits.Addr, abs_le, -abs_mul, hsum,LightMaskErase.time] <;> omega)
          try with_unfolding_none refine Ends.skip ?_)
        exact ⟨by simp,erasedB,erasedA,by simp [update_frame_setLocal]⟩
    · have hb : (⟨j,hj⟩ : Fin W) ∉ B := by
        intro hh
        exact hnbitB (by exact_mod_cast (eraseMask_lt_iff B ⟨j,hj⟩).mpr hh)
      have he := scanSet_succ_notMem A B hj hb
      apply Ends.skip
      exact ⟨by simp,erasedB,erasedA,by simp [update_frame_setLocal,he]⟩
  case done =>
    intro σ _ h
    exact h
  case bound =>
    rintro j _ hj _ ⟨eB,eA,rfl⟩
    (focus
      try have := Std.space_le (by assumption)
      try have := Std.const_le (by assumption)
      simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
  case after =>
    rintro _ ⟨eB,eA,rfl⟩
    have hc := hcard (A ∪ B)
    have hm := hmask (A ∪ B)
    (focus
      (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
      refine Ends.storeToThen (dst) ((A ∪ B).card : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] <;> first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => (focus
                      try have := Std.space_le (by assumption)
                      try have := Std.const_le (by assumption)
                      simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
    (focus
      (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
      refine Ends.setToThen (subsetMask (A ∪ B) : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] <;> first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => (focus
                      try have := Std.space_le (by assumption)
                      try have := Std.const_le (by assumption)
                      simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
    refine ⟨by simp,by simp,?_,?_⟩
    · intro i hi
      change Function.update μ₁ dst ((A ∪ B).card : ℤ) (work+i) = _
      rw [Function.update_of_ne (by omega)]
      exact hpowers i hi
    · intro i hi
      change Function.update μ₁ dst ((A ∪ B).card : ℤ) i = _
      rw [Function.update_of_ne (by omega)]
      exact hkept i (Or.inl hi.1)

def program : Program := [body 1 2,powTableBody,LightMaskErase.body 2]

theorem program_meets {μ : ℕ → ℤ} {W dst work d : ℕ} (A B : Finset (Fin W))
    (hw : (lim.space : ℤ) ≤ lim.word)
    (hdst : dst+1 ≤ work)
    (hspace : work+(W+1) ≤ lim.space)
    (hword : ((2^(W+1) : ℕ) : ℤ) ≤ lim.word)
    (hd : d+W+1 ≤ lim.depth) :
    Meets lim program 0 d [W,A.card,subsetMask A,subsetMask B,dst,work] μ (time W)
      (fun r μ' => r = (subsetMask (A ∪ B) : ℤ) ∧
        μ' dst = ((A ∪ B).card : ℤ) ∧ Powers μ' work W ∧
        KeptBut μ μ' work dst 1) :=
  meets rfl rfl rfl A B hw hdst hspace hword hd

theorem time_bound (W : ℕ) : time W ≤ 800*(W+1)^2 := by
  unfold time powTableTime LightMaskErase.time
  nlinarith

end ThreeSum.LightMaskUnion
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/


