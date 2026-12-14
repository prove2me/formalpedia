-- Prove2me | Definitions.hex_1a.hex_bc.Def_WSubmissionThreeSumLightQueryWeights
-- name    : WSubmissionThreeSumLightQueryWeights
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-14T14:39:39.554817+00:00
-- url     : https://prove2.me/theorems/1abc08b4-f230-571a-b868-85a41480a612
-- title:
--   W module Submission.ThreeSum.LightQueryWeights
-- statement:
--   Deterministic integer 3SUM in O(n^1.9202794081847461) word-RAM time: a single word-RAM program decides 3SUM on every instance, and for every kappa its running time is O(n^r) with r = 19202794081847461/10^16 on inputs of polynomial magnitude, for all sufficiently large word sizes. The internal threshold is 1920279408184742288378697551909589122/10^36, strictly below the stated rational. mvp593/math 3sum.
-- source:
--   mvp593/math 3sum/publish (Apache-2.0; Wang Jiong-han weighted cache, c0ldzy17/floration ternary construction, Wharton/Bojnal; benchmark Alman-Vassilevska Williams via Anthropic). Lean v4.33.1 native. Internal exponent 1920279408184742288378697551909589122/10^36; mission specialization at 19202794081847461/10^16 by norm_num.

import Definitions.hex_a2.hex_8b.Def_WSubmissionThreeSumQueryCoordinates
import Definitions.hex_5a.hex_bc.Def_WSubmissionThreeSumLightMaskErase
import Definitions.hex_e5.hex_c1.Def_WSubmissionThreeSumApspLangLibCopy
import Definitions.hex_8d.hex_b2.Def_WSubmissionThreeSumApspLangLibSeg
import Definitions.hex_53.hex_1b.Def_WSubmissionThreeSumLightSubsetAddress
import Definitions.hex_c4.hex_59.Def_WSubmissionThreeSumMaskErase
import Definitions.hex_d9.hex_25.Def_WSubmissionThreeSumSubsetAddress
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

/-!
# Constructing the compact coordinate-weight table of a query mask

A width-sized scan tests each bit using the checked deletion routine and
appends the corresponding power of two. The output has one cell per set
bit, while the available buffer and scratch are only linear in the width.
-/

namespace ThreeSum.LightQueryWeights

open Light ThreeSum.SubsetAddress ThreeSum.MaskErase ThreeSum.LightSubsetAddress
open QueryCoordinates

variable {lim : Limits} {P : Program}

def roundBody (pErase : ℕ) : Stmt :=
  .call pErase [v 0,v 6,v 1,v 0,v 3] 7 ;;
  .ite (v 7 <' v 1)
    (.store (v 2 +' v 5) (M (v 3 +' v 6)) ;; .set 5 (v 5 +' k 1))
    .skip

/-- Arguments: ambient width, query mask, output base, power scratch base. -/
def body (pPowers pErase : ℕ) : Stmt :=
  .call pPowers [v 3,v 0 +' k 1,k 2] 4 ;;
  .set 5 (k 0) ;;
  .for 6 (v 0) (roundBody pErase) ;;
  .set 0 (v 5)

def time (W : ℕ) : ℕ := powTableTime (W+1)+W*(LightMaskErase.time W+100)+100

def Inv {W : ℕ} (μ : ℕ → ℤ) (Q : Finset (Fin W))
    (dst work : ℕ) (powRet : ℤ) (j : ℕ) (σ : State) : Prop :=
  ∃ (r : ℤ) (μ' : ℕ → ℤ),
    σ = ⟨frame [W,subsetMask Q,dst,work,powRet,(positions Q j).length,j,r],μ'⟩ ∧
    SegN μ' dst (selectedPowers Q j) ∧ Powers μ' work W ∧
    KeptBut μ μ' work dst W

theorem meets {pMain pPowers pErase : ℕ}
    (hmain : P[pMain]? = some (body pPowers pErase))
    (hPowers : P[pPowers]? = some powTableBody)
    (hErase : P[pErase]? = some (LightMaskErase.body pErase))
    {μ : ℕ → ℤ} {W dst work d : ℕ} (Q : Finset (Fin W))
    (hw : (lim.space : ℤ) ≤ lim.word)
    (hdst : dst+W ≤ work)
    (hspace : work+(W+1) ≤ lim.space)
    (hword : ((2^(W+1) : ℕ) : ℤ) ≤ lim.word)
    (hd : d+W+1 ≤ lim.depth) :
    Meets lim P pMain d [W,subsetMask Q,dst,work] μ (time W)
      (fun r μ' => r = (Q.card : ℤ) ∧
        SegN μ' dst (selectedPowers Q W) ∧ Powers μ' work W ∧
        KeptBut μ μ' work dst W) := by
  have hbase : (2 : ℤ) ≤ lim.word := by
    have hh : (2^1 : ℕ) ≤ 2^(W+1) := Nat.pow_le_pow_right (by decide) (by omega)
    exact (by exact_mod_cast hh : (2 : ℤ) ≤ ((2^(W+1) : ℕ) : ℤ)).trans hword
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
    refine Ends.setToThen (0 : ℕ) ?_ ?_ ?_
    on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, powTableTime,LightMaskErase.time] <;> first | omega | (ring_nf; omega)) | omega | (simp [powTableTime,LightMaskErase.time] <;> first | omega | (ring_nf; omega)))
    on_goal -1 => (focus
                    try have := Std.space_le (by assumption)
                    try have := Std.const_le (by assumption)
                    simp [Limits.Addr, abs_le, -abs_mul, powTableTime,LightMaskErase.time] <;> omega)
    try with_unfolding_none refine Ends.skip ?_)
  refine Ends.pieceThen (Ends.for
    (T := W*(LightMaskErase.time W+80)+20)
    (Q := Inv μ Q dst work powRet W)
    (Inv μ Q dst work powRet) W (LightMaskErase.time W+60)
    ?start ?round ?done ?bound (hT := by (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] <;> first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega))))) ?after
  case start =>
    refine ⟨0,μ₁,?_,by simp [SegN],hpowers,?_⟩
    · simp [update_frame_setLocal]
      change frame [(W : ℤ),subsetMask Q,dst,work,powRet,0,0] =
        frame ([(W : ℤ),subsetMask Q,dst,work,powRet,0,0] ++ [0])
      exact (frame_append_zeros _ 1).symm
    · intro i hi
      exact hkept i (Or.inl hi.1)
  case round =>
    rintro j _ hj _ ⟨r,μ',rfl,hseg,hpowers',hkeep⟩
    have hcBound := positions_length_le Q j
    have hc := LightMaskErase.meets hErase μ' hw hspace hword hpowers'
      W j (subsetMask Q) le_rfl (Nat.le_of_lt hj) (subsetMask_isMask Q).1
      (d+1) (by omega)
    unfold roundBody
    (focus
      (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
      first | refine Ends.callToThen (hc _ (by omega)) ?_ ?_ ?_ ?_ | refine Ends.callToThen (hc) ?_ ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, LightMaskErase.time] <;> first | omega | (ring_nf; omega)) | omega | (simp [LightMaskErase.time] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => omega
      on_goal -1 => (focus
                      try have := Std.space_le (by assumption)
                      try have := Std.const_le (by assumption)
                      simp [Limits.Addr, abs_le, -abs_mul, LightMaskErase.time] <;> omega)
      on_goal -1 => (rintro erased μ₂ ⟨herased,hmem⟩ <;> try with_unfolding_none refine Ends.skip ?_))
    subst μ₂
    (focus
      (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
      refine Ends.iteIffThen ((eraseMask W j (subsetMask Q) : ℤ) < (subsetMask Q : ℤ)) (fun hbit => ?_) (fun hnbit => ?_) ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, herased,LightMaskErase.time] <;> first | omega | (ring_nf; omega)) | omega | (simp [herased,LightMaskErase.time] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => (focus
                      try have := Std.space_le (by assumption)
                      try have := Std.const_le (by assumption)
                      simp [Limits.Addr, abs_le, -abs_mul, herased,LightMaskErase.time] <;> omega)
      all_goals (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_))
    · have ha : (⟨j,hj⟩ : Fin W) ∈ Q :=
        (eraseMask_lt_iff Q ⟨j,hj⟩).mp (by exact_mod_cast hbit)
      have hnat : j ∈ natPositions Q := Finset.mem_map.mpr ⟨⟨j,hj⟩,ha,rfl⟩
      have hnext := selectedPowers_succ Q j
      rw [if_pos hnat] at hnext
      have hlen : (positions Q (j+1)).length = (positions Q j).length+1 := by
        rw [positions_succ,if_pos hnat]
        simp
      have hread := hpowers' j (Nat.le_of_lt hj)
      have hvalWord : ((2^j : ℕ) : ℤ) ≤ lim.word := by
        have hh : (2^j : ℕ) ≤ 2^(W+1) := Nat.pow_le_pow_right (by decide) (by omega)
        exact (by exact_mod_cast hh : ((2^j : ℕ) : ℤ) ≤ ((2^(W+1) : ℕ) : ℤ)).trans hword
      (focus
        (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
        refine Ends.storeToThen (dst+(positions Q j).length) (2^j : ℕ) ?_ ?_ ?_
        on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, LightMaskErase.time,hread] <;> first | omega | (ring_nf; omega)) | omega | (simp [LightMaskErase.time,hread] <;> first | omega | (ring_nf; omega)))
        on_goal -1 => (focus
                        try have := Std.space_le (by assumption)
                        try have := Std.const_le (by assumption)
                        simp [Limits.Addr, abs_le, -abs_mul, LightMaskErase.time,hread] <;> omega)
        try with_unfolding_none refine Ends.skip ?_)
      (focus
        (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
        refine Ends.setToThen ((positions Q j).length+1 : ℕ) ?_ ?_ ?_
        on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, LightMaskErase.time] <;> first | omega | (ring_nf; omega)) | omega | (simp [LightMaskErase.time] <;> first | omega | (ring_nf; omega)))
        on_goal -1 => (focus
                        try have := Std.space_le (by assumption)
                        try have := Std.const_le (by assumption)
                        simp [Limits.Addr, abs_le, -abs_mul, LightMaskErase.time] <;> omega)
        try with_unfolding_none refine Ends.skip ?_)
      refine ⟨by simp,erased,
        Function.update μ' (dst+(positions Q j).length) ((2^j : ℕ) : ℤ),?_,?_,?_,?_⟩
      · simp [update_frame_setLocal,hlen]
      · rw [hnext]
        simpa only [selectedPowers_length] using SegN.snoc hseg (2^j)
      · intro i hi
        change Function.update μ' (dst+(positions Q j).length) ((2^j : ℕ) : ℤ) (work+i) = _
        rw [Function.update_of_ne (by omega)]
        exact hpowers' i hi
      · intro i hi
        change Function.update μ' (dst+(positions Q j).length) ((2^j : ℕ) : ℤ) i = _
        rw [Function.update_of_ne (by omega)]
        exact hkeep i hi
    · have ha : (⟨j,hj⟩ : Fin W) ∉ Q := by
        intro hh
        exact hnbit (by exact_mod_cast (eraseMask_lt_iff Q ⟨j,hj⟩).mpr hh)
      have hnat : j ∉ natPositions Q := by
        intro hh
        obtain ⟨i,hi,hij⟩ := Finset.mem_map.mp hh
        exact ha ((Fin.ext hij : i = ⟨j,hj⟩) ▸ hi)
      have hpos : positions Q (j+1) = positions Q j := by
        rw [positions_succ,if_neg hnat,List.append_nil]
      have hnext : selectedPowers Q (j+1) = selectedPowers Q j := by
        rw [selectedPowers_succ,if_neg hnat,List.append_nil]
      apply Ends.skip
      refine ⟨by simp,erased,μ',?_,?_,hpowers',hkeep⟩
      · simp [update_frame_setLocal,hpos]
      · rwa [hnext]
  case done =>
    intro σ _ h
    exact h
  case bound =>
    rintro j _ hj _ ⟨r,μ',rfl,hseg,hpowers',hkeep⟩
    (focus
      try have := Std.space_le (by assumption)
      try have := Std.const_le (by assumption)
      simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
  case after =>
    rintro _ ⟨r,μ',rfl,hseg,hpowers',hkeep⟩
    have hc := positions_length_le Q W
    (focus
      (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
      refine Ends.setToThen (Q.card : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, positions_length] <;> first | omega | (ring_nf; omega)) | omega | (simp [positions_length] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => (focus
                      try have := Std.space_le (by assumption)
                      try have := Std.const_le (by assumption)
                      simp [Limits.Addr, abs_le, -abs_mul, positions_length] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
    exact ⟨by simp,hseg,hpowers',hkeep⟩

def program : Program := [body 1 2,powTableBody,LightMaskErase.body 2]

theorem program_meets {μ : ℕ → ℤ} {W dst work d : ℕ}
    (Q : Finset (Fin W))
    (hw : (lim.space : ℤ) ≤ lim.word)
    (hdst : dst+W ≤ work)
    (hspace : work+(W+1) ≤ lim.space)
    (hword : ((2^(W+1) : ℕ) : ℤ) ≤ lim.word)
    (hd : d+W+1 ≤ lim.depth) :
    Meets lim program 0 d [W,subsetMask Q,dst,work] μ (time W)
      (fun r μ' => r = (Q.card : ℤ) ∧
        SegN μ' dst (selectedPowers Q W) ∧ Powers μ' work W ∧
        KeptBut μ μ' work dst W) :=
  meets rfl rfl rfl Q hw hdst hspace hword hd

theorem weights_of_segment {μ : ℕ → ℤ} {W dst : ℕ} {Q : Finset (Fin W)}
    (hseg : SegN μ dst (selectedPowers Q W)) :
    LightWeightedEnumeration.Weights μ dst Q.card (weights Q) := by
  intro i hi
  have hi' : i < (selectedPowers Q W).length := by simpa using hi
  simpa only [weights,List.getD_eq_getElem _ _ hi',List.getElem?_eq_getElem hi',Option.getD_some]
    using hseg.read hi'

theorem time_bound (W : ℕ) : time W ≤ 500*(W+1)^2 := by
  unfold time powTableTime LightMaskErase.time
  nlinarith

end ThreeSum.LightQueryWeights
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/


