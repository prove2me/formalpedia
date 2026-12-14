-- Prove2me | Definitions.hex_d5.hex_69.Def_WSubmissionWeightedFrozenBranches
-- name    : WSubmissionWeightedFrozenBranches
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-14T08:35:44.334625+00:00
-- url     : https://prove2.me/theorems/d569a66e-87b0-54de-8ea6-f4423b13c063
-- title:
--   W module Submission.Weighted.FrozenBranches
-- statement:
--   Deterministic integer 3SUM in O(n^1.9202794081847461) word-RAM time: a single word-RAM program decides 3SUM on every instance, and for every kappa its running time is O(n^r) with r = 19202794081847461/10^16 on inputs of polynomial magnitude, for all sufficiently large word sizes. The internal threshold is 1920279408184742288378697551909589122/10^36, strictly below the stated rational. mvp593/math 3sum.
-- source:
--   mvp593/math 3sum/publish (Apache-2.0; Wang Jiong-han weighted cache, c0ldzy17/floration ternary construction, Wharton/Bojnal; benchmark Alman-Vassilevska Williams via Anthropic). Lean v4.33.1 native. Internal exponent 1920279408184742288378697551909589122/10^36; mission specialization at 19202794081847461/10^16 by norm_num.

import Definitions.hex_da.hex_1a.Def_WSubmissionWeightedEnumeration
import Definitions.hex_f3.hex_3d.Def_WSubmissionWeightedFrozen
import Definitions.hex_d7.hex_e9.Def_WSubmissionThreeSumTernaryFrozenQueryStages
import Definitions.hex_6a.hex_7b.Def_WSubmissionThreeSumApspLangRegions
import Definitions.hex_b9.hex_89.Def_WSubmissionThreeSumTernaryQuery
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
/-
Adapted from c0ldzy17/Joshua Wharton, proof-factory/3sum-bound,
commit 8af82141280754b0c46d3dacb926426265da6f99. Apache-2.0.
Local change: cache digit costs (0,1705524319087108937388754,3413539902549447179746664); ordinary algebraic rank unchanged.
-/

namespace ThreeSum.LightWeightedFrozenQuery
open Light ThreeSum.TernaryQuery
open ThreeSum.WeightedEnumeration (digitCost)
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
attribute [local irreducible] Nat.sub Nat.add Nat.mul

def branches (pSelf : ℕ) : Stmt :=
  .ite (v 13 =' k 0)
    (.call pSelf (childArgs (v 14) (k 0)) 0)
    (.ite (v 13 =' k 1)
      (.call pSelf (childArgs (v 14) (k 1705524319087108937388754)) 18 ;;
        .call pSelf (childArgs (v 15) (k 0)) 19 ;;
        .set 0 (v 19 -' v 18))
      (.call pSelf (childArgs (v 14) (k 3413539902549447179746664)) 18 ;;
        .call pSelf (childArgs (v 15) (k 1708015583462338242357910)) 19 ;;
        .call pSelf (childArgs (v 4) (k 0)) 20 ;;
        .set 0 (v 20 -' k 2 *' v 19 +' v 18)))

def preparedInputs (N K rank cut : ℕ) (code : ℤ)
    (bankCodes bankCount bankValues nearCodes nearCount nearValues powers L : ℕ)
    (q : Fin 3) (c0 c1 : ℤ) : List ℤ :=
  inputs N (K+1) rank cut code bankCodes bankCount bankValues nearCodes nearCount nearValues powers L ++
    [(q.val : ℤ),c0,c1,(K : ℤ)]

variable {lim : Limits} {P : Program}

theorem branches_meets {pSelf d : ℕ}
    (N K rank cut bankCodes bankCount bankValues nearCodes nearCount nearValues powers L : ℕ)
    (code c0 c1 : ℤ) (q : Fin 3) (f : Fin 3 → ℤ) (t : Fin 3 → ℕ)
    (μ : ℕ → ℤ)
    (hargs : ∀ x ∈ preparedInputs N K rank cut code bankCodes bankCount bankValues
      nearCodes nearCount nearValues powers L q c0 c1, |x| ≤ lim.word)
    (hword : 4 * (max (|f 0|) (max (|f 1|) (|f 2|))) + 3 ≤ lim.word)
    (hrank : digitCost q.val ≤ rank) (hd : d+1 ≤ lim.depth)
    (hchild : ∀ r : Fin 3, r ≤ q → Meets lim P pSelf (d+1)
      (inputs N K (rank-(digitCost q.val-digitCost r.val)) cut
        (if r=0 then c0 else if r=1 then c1 else code)
        bankCodes bankCount bankValues nearCodes nearCount nearValues powers L) μ (t r)
      (fun v μ' => v=f r ∧ μ'=μ)) :
    Ends lim P d (branches pSelf) ⟨frame (preparedInputs N K rank cut code bankCodes bankCount bankValues
      nearCodes nearCount nearValues powers L q c0 c1),μ⟩
      (t 0+t 1+t 2+200)
      (fun σ => σ.loc 0 = inverseDigit f q ∧ σ.mem=μ) := by
  have ha (x : ℤ) (hx : x ∈ preparedInputs N K rank cut code bankCodes bankCount bankValues
      nearCodes nearCount nearValues powers L q c0 c1) := abs_le.mp (hargs x hx)
  have hN := ha N (by simp [preparedInputs,inputs])
  have hK := ha K (by simp [preparedInputs,inputs])
  have hR := ha rank (by simp [preparedInputs,inputs])
  have hT := ha cut (by simp [preparedInputs,inputs])
  have hC := ha code (by simp [preparedInputs,inputs])
  have hBC := ha bankCodes (by simp [preparedInputs,inputs])
  have hBN := ha bankCount (by simp [preparedInputs,inputs])
  have hBV := ha bankValues (by simp [preparedInputs,inputs])
  have hNC := ha nearCodes (by simp [preparedInputs,inputs])
  have hNN := ha nearCount (by simp [preparedInputs,inputs])
  have hNV := ha nearValues (by simp [preparedInputs,inputs])
  have hP := ha powers (by simp [preparedInputs,inputs])
  have hL := ha L (by simp [preparedInputs,inputs])
  have hC0 := ha c0 (by simp [preparedInputs,inputs])
  have hC1 := ha c1 (by simp [preparedInputs,inputs])
  have hf0 := abs_le.mp (le_max_left (|f 0|) (max (|f 1|) (|f 2|)))
  have hf1 := abs_le.mp ((le_max_left (|f 1|) (|f 2|)).trans (le_max_right (|f 0|) (max (|f 1|) (|f 2|))))
  have hf2 := abs_le.mp ((le_max_right (|f 1|) (|f 2|)).trans (le_max_right (|f 0|) (max (|f 1|) (|f 2|))))
  have hm : 0 ≤ max (|f 0|) (max (|f 1|) (|f 2|)) := (abs_nonneg (f 0)).trans (le_max_left _ _)
  have hcast (a : ℕ) (ha : a ≤ rank) : (rank : ℤ)-(a : ℤ)=((rank-a : ℕ) : ℤ) := by omega
  have hdropFirst (a : ℕ) (ha : a ≤ digitCost q.val) := hcast a (ha.trans hrank)
  unfold branches childArgs preparedInputs inputs
  fin_cases q
  · have hc := hchild 0 (by decide)
    simp [inputs] at hc
    (focus
      (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
      refine Ends.iteIffThen ((0 : ℤ) = 0) (fun he => ?_) (fun hn => ?_) ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] <;> first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => (focus
                      try have := Std.space_le (by assumption)
                      try have := Std.const_le (by assumption)
                      simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
      all_goals (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_))
    · (focus
      (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
      first | refine Ends.callToThen (hc _ (by omega)) ?_ ?_ ?_ ?_ | refine Ends.callToThen (hc) ?_ ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, inputs] <;> first | omega | (ring_nf; omega)) | omega | (simp [inputs] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => omega
      on_goal -1 => (focus
                      try have := Std.space_le (by assumption)
                      try have := Std.const_le (by assumption)
                      simp [Limits.Addr, abs_le, -abs_mul, inputs] <;> omega)
      on_goal -1 => (rintro v μ' ⟨hv,hm⟩ <;> try with_unfolding_none refine Ends.skip ?_))
      exact ⟨by simpa [inverseDigit] using hv,hm⟩
    · exfalso; exact hn rfl
  · have hc0 := hchild 0 (by decide)
    have hc1 := hchild 1 (by decide)
    norm_num [inputs,digitCost] at hc0 hc1 hrank 
    have hdrop := hdropFirst 1705524319087108937388754 (by decide)
    (focus
      (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
      refine Ends.iteIffThen ((1 : ℤ) = 0) (fun he => ?_) (fun hn => ?_) ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] <;> first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => (focus
                      try have := Std.space_le (by assumption)
                      try have := Std.const_le (by assumption)
                      simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
      all_goals (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_))
    · exfalso; omega
    · (focus
        (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
        refine Ends.iteIffThen ((1 : ℤ) = 1) (fun he => ?_) (fun hn => ?_) ?_ ?_
        on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] <;> first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega)))
        on_goal -1 => (focus
                        try have := Std.space_le (by assumption)
                        try have := Std.const_le (by assumption)
                        simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
        all_goals (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_))
      · (focus
        (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
        first | refine Ends.callToThen (hc0 _ (by omega)) ?_ ?_ ?_ ?_ | refine Ends.callToThen (hc0) ?_ ?_ ?_ ?_
        on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hdrop] <;> first | omega | (ring_nf; omega)) | omega | (simp [hdrop] <;> first | omega | (ring_nf; omega)))
        on_goal -1 => omega
        on_goal -1 => (focus
                        try have := Std.space_le (by assumption)
                        try have := Std.const_le (by assumption)
                        simp [Limits.Addr, abs_le, -abs_mul, hdrop] <;> omega)
        on_goal -1 => (rintro v0 μ0 ⟨hv0,hm0⟩ <;> try with_unfolding_none refine Ends.skip ?_))
        subst μ0
        (focus
          (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
          first | refine Ends.callToThen (hc1 _ (by omega)) ?_ ?_ ?_ ?_ | refine Ends.callToThen (hc1) ?_ ?_ ?_ ?_
          on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] <;> first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega)))
          on_goal -1 => omega
          on_goal -1 => (focus
                          try have := Std.space_le (by assumption)
                          try have := Std.const_le (by assumption)
                          simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
          on_goal -1 => (rintro v1 μ1 ⟨hv1,hm1⟩ <;> try with_unfolding_none refine Ends.skip ?_))
        subst μ1
        (focus
          (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
          refine Ends.setToThen (f 1-f 0) ?_ ?_ ?_
          on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hv0,hv1] <;> first | omega | (ring_nf; omega)) | omega | (simp [hv0,hv1] <;> first | omega | (ring_nf; omega)))
          on_goal -1 => (focus
                          try have := Std.space_le (by assumption)
                          try have := Std.const_le (by assumption)
                          simp [Limits.Addr, abs_le, -abs_mul, hv0,hv1] <;> omega)
          try with_unfolding_none refine Ends.skip ?_)
        exact ⟨by simp [inverseDigit],rfl⟩
      · exfalso; exact hn rfl
  · have hc0 := hchild 0 (by decide)
    have hc1 := hchild 1 (by decide)
    have hc2 := hchild 2 (by decide)
    norm_num [inputs,digitCost] at hc0 hc1 hc2 hrank 
    have hdrop1 := hdropFirst 1708015583462338242357910 (by decide)
    have hdrop2 := hdropFirst 3413539902549447179746664 (by decide)
    (focus
      (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
      refine Ends.iteIffThen ((2 : ℤ) = 0) (fun he => ?_) (fun hn => ?_) ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] <;> first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => (focus
                      try have := Std.space_le (by assumption)
                      try have := Std.const_le (by assumption)
                      simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
      all_goals (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_))
    · exfalso; omega
    · (focus
        (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
        refine Ends.iteIffThen ((2 : ℤ) = 1) (fun he => ?_) (fun hn => ?_) ?_ ?_
        on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] <;> first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega)))
        on_goal -1 => (focus
                        try have := Std.space_le (by assumption)
                        try have := Std.const_le (by assumption)
                        simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
        all_goals (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_))
      · exfalso; omega
      · (focus
        (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
        first | refine Ends.callToThen (hc0 _ (by omega)) ?_ ?_ ?_ ?_ | refine Ends.callToThen (hc0) ?_ ?_ ?_ ?_
        on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hdrop2] <;> first | omega | (ring_nf; omega)) | omega | (simp [hdrop2] <;> first | omega | (ring_nf; omega)))
        on_goal -1 => omega
        on_goal -1 => (focus
                        try have := Std.space_le (by assumption)
                        try have := Std.const_le (by assumption)
                        simp [Limits.Addr, abs_le, -abs_mul, hdrop2] <;> omega)
        on_goal -1 => (rintro v0 μ0 ⟨hv0,hm0⟩ <;> try with_unfolding_none refine Ends.skip ?_))
        subst μ0
        (focus
          (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
          first | refine Ends.callToThen (hc1 _ (by omega)) ?_ ?_ ?_ ?_ | refine Ends.callToThen (hc1) ?_ ?_ ?_ ?_
          on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hdrop1] <;> first | omega | (ring_nf; omega)) | omega | (simp [hdrop1] <;> first | omega | (ring_nf; omega)))
          on_goal -1 => omega
          on_goal -1 => (focus
                          try have := Std.space_le (by assumption)
                          try have := Std.const_le (by assumption)
                          simp [Limits.Addr, abs_le, -abs_mul, hdrop1] <;> omega)
          on_goal -1 => (rintro v1 μ1 ⟨hv1,hm1⟩ <;> try with_unfolding_none refine Ends.skip ?_))
        subst μ1
        (focus
          (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
          first | refine Ends.callToThen (hc2 _ (by omega)) ?_ ?_ ?_ ?_ | refine Ends.callToThen (hc2) ?_ ?_ ?_ ?_
          on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] <;> first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega)))
          on_goal -1 => omega
          on_goal -1 => (focus
                          try have := Std.space_le (by assumption)
                          try have := Std.const_le (by assumption)
                          simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
          on_goal -1 => (rintro v2 μ2 ⟨hv2,hm2⟩ <;> try with_unfolding_none refine Ends.skip ?_))
        subst μ2
        (focus
          (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
          refine Ends.setToThen (f 2-2*f 1+f 0) ?_ ?_ ?_
          on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hv0,hv1,hv2] <;> first | omega | (ring_nf; omega)) | omega | (simp [hv0,hv1,hv2] <;> first | omega | (ring_nf; omega)))
          on_goal -1 => (focus
                          try have := Std.space_le (by assumption)
                          try have := Std.const_le (by assumption)
                          simp [Limits.Addr, abs_le, -abs_mul, hv0,hv1,hv2] <;> omega)
          try with_unfolding_none refine Ends.skip ?_)
        exact ⟨by simp [inverseDigit],rfl⟩

end ThreeSum.LightWeightedFrozenQuery
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/


