-- Prove2me | Definitions.hex_59.hex_7d.Def_WSubmissionThreeSumLightReportingSuffixLower
-- name    : WSubmissionThreeSumLightReportingSuffixLower
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-14T18:14:58.379526+00:00
-- url     : https://prove2.me/theorems/597d1435-402b-5a52-9915-4121d0e09450
-- title:
--   W module Submission.ThreeSum.LightReportingSuffixLower
-- statement:
--   Deterministic integer 3SUM in O(n^1.9202794081847461) word-RAM time: a single word-RAM program decides 3SUM on every instance, and for every kappa its running time is O(n^r) with r = 19202794081847461/10^16 on inputs of polynomial magnitude, for all sufficiently large word sizes. The internal threshold is 1920279408184742288378697551909589122/10^36, strictly below the stated rational. mvp593/math 3sum.
-- source:
--   mvp593/math 3sum/publish (Apache-2.0; Wang Jiong-han weighted cache, c0ldzy17/floration ternary construction, Wharton/Bojnal; benchmark Alman-Vassilevska Williams via Anthropic). Lean v4.33.1 native. Internal exponent 1920279408184742288378697551909589122/10^36; mission specialization at 19202794081847461/10^16 by norm_num.

import Definitions.hex_9a.hex_fb.Def_WSubmissionThreeSumLightReportingSuffixCell
import Definitions.hex_6a.hex_7b.Def_WSubmissionThreeSumApspLangRegions
import Definitions.hex_ba.hex_ac.Def_WSubmissionThreeSumApspLangTactics
import Definitions.hex_53.hex_1b.Def_WSubmissionThreeSumLightSubsetAddress
import Definitions.hex_d9.hex_25.Def_WSubmissionThreeSumSubsetAddress
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

/-!
# Actual global-to-local suffix-mask conversion

The program constructs powers once, tests each suffix coordinate using the
verified mask-bit procedure, and accumulates its local power. Runtime is
quadratic in the width, independent of the numeric mask value.
-/

namespace ThreeSum.LightReportingSuffixLower

open Light Finset ThreeSum.SubsetAddress ThreeSum.LightSubsetAddress
open ReportingHostSuffix MaskErase

variable {lim : Limits} {P : Program}

def scanMask {V : ℕ} (S : Finset (Fin V)) (j : ℕ) : ℕ :=
  subsetMask (S.filter fun i => i.val < j)

@[simp] theorem scanMask_zero {V : ℕ} (S : Finset (Fin V)) : scanMask S 0 = 0 := by
  simp [scanMask]

@[simp] theorem scanMask_all {V : ℕ} (S : Finset (Fin V)) : scanMask S V = subsetMask S := by
  have he : S.filter (fun i => i.val < V) = S := Finset.filter_true_of_mem (fun i _ => i.isLt)
  rw [scanMask,he]

theorem scanMask_succ {V j : ℕ} (S : Finset (Fin V)) (hj : j < V) :
    scanMask S (j+1) = scanMask S j+if (⟨j,hj⟩ : Fin V) ∈ S then 2^j else 0 := by
  let i : Fin V := ⟨j,hj⟩
  have hf : S.filter (fun x => x.val < j+1) =
      if i ∈ S then insert i (S.filter fun x => x.val < j) else S.filter fun x => x.val < j := by
    ext x
    by_cases he : x = i
    · subst x
      by_cases hs : i ∈ S <;> simp [hs,i]
    · have hx : x.val ≠ j := by intro hv; apply he; exact Fin.ext hv
      by_cases hs : i ∈ S <;> simp only [hs,ite_true,ite_false,Finset.mem_filter,Finset.mem_insert,he,false_or]
      <;> constructor <;> rintro ⟨hxs,hxj⟩ <;> exact ⟨hxs,by omega⟩
  unfold scanMask
  rw [hf]
  by_cases hs : i ∈ S
  · rw [if_pos hs]
    rw [MaskDifference.subsetMask_sum,Finset.sum_insert (by simp [i])]
    rw [MaskDifference.subsetMask_sum]
    simp only [i,hs,ite_true]
    omega
  · simp only [hs,ite_false,i,Nat.add_zero]

def roundBody (pErase : ℕ) : Stmt :=
  .call pErase [v 0,v 2 +' v 7,v 3,v 0,v 4] 8 ;;
  .ite (v 8 =' v 3) .skip (.set 6 (v 6 +' M (v 4 +' v 7)))

def body (pPowers pErase : ℕ) : Stmt :=
  .call pPowers [v 4,v 0 +' k 1,k 2] 5 ;;
  .set 6 (k 0) ;;
  .for 7 (v 1) (roundBody pErase) ;;
  .set 0 (v 6)

def time (W V : ℕ) : ℕ := powTableTime (W+1)+V*(LightMaskErase.time W+100)+100

def Inv {W V offset : ℕ} (hfit : offset+V ≤ W) (S : Finset (Fin V))
    (μ : ℕ → ℤ) (powers : ℕ) (ret : ℤ) (j : ℕ) (σ : State) : Prop :=
  ∃ r : ℤ, σ = ⟨frame [W,V,offset,subsetMask (liftSet hfit S),powers,ret,scanMask S j,j,r],μ⟩

theorem meets {pMain pPowers pErase : ℕ}
    (hmain : P[pMain]? = some (body pPowers pErase))
    (hpowers : P[pPowers]? = some powTableBody)
    (herase : P[pErase]? = some (LightMaskErase.body pErase))
    {μ : ℕ → ℤ} {W V offset powers d : ℕ} (hfit : offset+V ≤ W) (S : Finset (Fin V))
    (hw : (lim.space : ℤ) ≤ lim.word)
    (hspace : powers+(W+1) ≤ lim.space)
    (hword : ((2^(W+1) : ℕ) : ℤ) ≤ lim.word)
    (hd : d+W+1 ≤ lim.depth) :
    Meets lim P pMain d [W,V,offset,subsetMask (liftSet hfit S),powers] μ (time W V)
      (fun r μ' => r = (subsetMask S : ℤ) ∧ Powers μ' powers W ∧ Kept μ μ' powers) := by
  have hV : V ≤ W := by omega
  have htwo : (2 : ℤ) ≤ lim.word := by
    have hp : (2^1 : ℕ) ≤ 2^(W+1) := Nat.pow_le_pow_right (by decide) (by omega)
    exact (by exact_mod_cast hp : (2 : ℤ) ≤ ((2^(W+1) : ℕ) : ℤ)).trans hword
  have hpartWord (j : ℕ) : (scanMask S j : ℤ) ≤ lim.word := by
    have hp : scanMask S j ≤ 2^(W+1) :=
      (Nat.le_of_lt (subsetMask_isMask (S.filter fun i => i.val < j)).1).trans
        (Nat.pow_le_pow_right (by decide) (by omega))
    exact (by exact_mod_cast hp : (scanMask S j : ℤ) ≤ ((2^(W+1) : ℕ) : ℤ)).trans hword
  apply Meets.of_body hmain
  unfold body time
  have hp := powTable_meets (P := P) (d := d+1) (μ := μ) (dst := powers) (L := W+1) (b := 2)
    hpowers hw hspace (by
      intro j hj
      exact (Int.ofNat_le.mpr (Nat.pow_le_pow_right (by decide) hj)).trans hword)
  (focus
    (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
    first | refine Ends.callToThen (hp _ (by omega)) ?_ ?_ ?_ ?_ | refine Ends.callToThen (hp) ?_ ?_ ?_ ?_
    on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, powTableTime,LightMaskErase.time] <;> first | omega | (ring_nf; omega)) | omega | (simp [powTableTime,LightMaskErase.time] <;> first | omega | (ring_nf; omega)))
    on_goal -1 => omega
    on_goal -1 => (focus
                    try have := Std.space_le (by assumption)
                    try have := Std.const_le (by assumption)
                    simp [Limits.Addr, abs_le, -abs_mul, powTableTime,LightMaskErase.time] <;> omega)
    on_goal -1 => (rintro ret μ₁ ⟨hpows,hkeepPowers⟩ <;> try with_unfolding_none refine Ends.skip ?_))
  have hPowers : Powers μ₁ powers W := powers_of_segment hpows
  (focus
    (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
    refine Ends.setToThen (0 : ℕ) ?_ ?_ ?_
    on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, LightMaskErase.time] <;> first | omega | (ring_nf; omega)) | omega | (simp [LightMaskErase.time] <;> first | omega | (ring_nf; omega)))
    on_goal -1 => (focus
                    try have := Std.space_le (by assumption)
                    try have := Std.const_le (by assumption)
                    simp [Limits.Addr, abs_le, -abs_mul, LightMaskErase.time] <;> omega)
    try with_unfolding_none refine Ends.skip ?_)
  refine Ends.pieceThen (Ends.for
    (T := V*(LightMaskErase.time W+90)+20)
    (Q := Inv hfit S μ₁ powers ret V) (Inv hfit S μ₁ powers ret)
    V (LightMaskErase.time W+80) ?start ?round ?done ?bound (hT := by (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] <;> first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega))))) ?after
  case start =>
    refine ⟨0,?_⟩
    simp [update_frame_setLocal]
    change frame [(W : ℤ),V,offset,subsetMask (liftSet hfit S),powers,ret,0,0] =
      frame ([(W : ℤ),V,offset,subsetMask (liftSet hfit S),powers,ret,0,0] ++ [0])
    exact (frame_append_zeros _ 1).symm
  case round =>
    rintro j _ hj _ ⟨r,rfl⟩
    have he := LightMaskErase.meets herase μ₁ hw hspace hword hPowers
      W (offset+j) (subsetMask (liftSet hfit S)) le_rfl (by omega)
      (subsetMask_isMask _).1 (d+1) (by omega)
    have hbit : eraseMask W (offset+j) (subsetMask (liftSet hfit S)) ≠ subsetMask (liftSet hfit S) ↔
        (⟨j,hj⟩ : Fin V) ∈ S := by
      simpa [liftSet] using eraseMask_ne_iff (liftSet hfit S) (shiftEmbedding offset hfit ⟨j,hj⟩)
    unfold roundBody
    (focus
      (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
      first | refine Ends.callToThen (he _ (by omega)) ?_ ?_ ?_ ?_ | refine Ends.callToThen (he) ?_ ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, LightMaskErase.time] <;> first | omega | (ring_nf; omega)) | omega | (simp [LightMaskErase.time] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => omega
      on_goal -1 => (focus
                      try have := Std.space_le (by assumption)
                      try have := Std.const_le (by assumption)
                      simp [Limits.Addr, abs_le, -abs_mul, LightMaskErase.time] <;> omega)
      on_goal -1 => (rintro found μ₂ ⟨hfound,hmem⟩ <;> try with_unfolding_none refine Ends.skip ?_))
    subst μ₂
    (focus
      (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
      refine Ends.iteIffThen (found = (subsetMask (liftSet hfit S) : ℤ)) (fun heq => ?_) (fun hne => ?_) ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, LightMaskErase.time] <;> first | omega | (ring_nf; omega)) | omega | (simp [LightMaskErase.time] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => (focus
                      try have := Std.space_le (by assumption)
                      try have := Std.const_le (by assumption)
                      simp [Limits.Addr, abs_le, -abs_mul, LightMaskErase.time] <;> omega)
      all_goals (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_))
    · have hs : (⟨j,hj⟩ : Fin V) ∉ S := by
        intro hs
        exact (hbit.mpr hs) (by exact_mod_cast hfound.symm.trans heq)
      with_unfolding_none refine Ends.skip ?_
      refine ⟨by simp,found,?_⟩
      simp [update_frame_setLocal,scanMask_succ S hj,hs]
    · have hs : (⟨j,hj⟩ : Fin V) ∈ S := by
        apply hbit.mp
        intro heq
        apply hne
        rw [hfound,heq]
      have hpj := hPowers j (by omega)
      have hsum : (scanMask S j : ℤ)+μ₁ (powers+j) = (scanMask S (j+1) : ℤ) := by
        rw [hpj,scanMask_succ S hj,if_pos hs]
        push_cast
        rfl
      have hbound := hpartWord (j+1)
      (focus
        (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
        refine Ends.setToThen (scanMask S (j+1) : ℕ) ?_ ?_ ?_
        on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hsum,LightMaskErase.time] <;> first | omega | (ring_nf; omega)) | omega | (simp [hsum,LightMaskErase.time] <;> first | omega | (ring_nf; omega)))
        on_goal -1 => (focus
                        try have := Std.space_le (by assumption)
                        try have := Std.const_le (by assumption)
                        simp [Limits.Addr, abs_le, -abs_mul, hsum,LightMaskErase.time] <;> omega)
        try with_unfolding_none refine Ends.skip ?_)
      refine ⟨by simp,found,?_⟩
      simp [update_frame_setLocal]
  case done =>
    intro σ _ h
    exact h
  case bound =>
    rintro j _ hj _ ⟨r,rfl⟩
    (focus
      try have := Std.space_le (by assumption)
      try have := Std.const_le (by assumption)
      simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
  case after =>
    rintro _ ⟨r,rfl⟩
    have hbound := hpartWord V
    (focus
      (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
      refine Ends.setToThen (subsetMask S : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, scanMask_all] <;> first | omega | (ring_nf; omega)) | omega | (simp [scanMask_all] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => (focus
                      try have := Std.space_le (by assumption)
                      try have := Std.const_le (by assumption)
                      simp [Limits.Addr, abs_le, -abs_mul, scanMask_all] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
    refine ⟨by simp,hPowers,?_⟩
    intro i hi
    exact hkeepPowers i (Or.inl hi)

def program : Program := [body 1 2,powTableBody,LightMaskErase.body 2]

theorem time_bound {W V : ℕ} (hV : V ≤ W) : time W V ≤ 400*(W+1)^2 := by
  have hm := Nat.mul_le_mul_right (LightMaskErase.time W+100) hV
  unfold time powTableTime LightMaskErase.time at *
  nlinarith

end ThreeSum.LightReportingSuffixLower
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/


