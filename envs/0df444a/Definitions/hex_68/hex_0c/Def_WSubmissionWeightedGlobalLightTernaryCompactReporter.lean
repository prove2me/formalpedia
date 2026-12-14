-- Prove2me | Definitions.hex_68.hex_0c.Def_WSubmissionWeightedGlobalLightTernaryCompactReporter
-- name    : WSubmissionWeightedGlobalLightTernaryCompactReporter
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-14T15:40:18.508798+00:00
-- url     : https://prove2.me/theorems/680c5cfe-f436-5723-b03b-fa38d40b8f8c
-- title:
--   W module Submission.Weighted.Global.LightTernaryCompactReporter
-- statement:
--   Deterministic integer 3SUM in O(n^1.9202794081847461) word-RAM time: a single word-RAM program decides 3SUM on every instance, and for every kappa its running time is O(n^r) with r = 19202794081847461/10^16 on inputs of polynomial magnitude, for all sufficiently large word sizes. The internal threshold is 1920279408184742288378697551909589122/10^36, strictly below the stated rational. mvp593/math 3sum.
-- source:
--   mvp593/math 3sum/publish (Apache-2.0; Wang Jiong-han weighted cache, c0ldzy17/floration ternary construction, Wharton/Bojnal; benchmark Alman-Vassilevska Williams via Anthropic). Lean v4.33.1 native. Internal exponent 1920279408184742288378697551909589122/10^36; mission specialization at 19202794081847461/10^16 by norm_num.

import Definitions.hex_1e.hex_ae.Def_WSubmissionWeightedGlobalBank
import Definitions.hex_36.hex_10.Def_WSubmissionWeightedGlobalLightTernaryMomentReporter
import Definitions.hex_e5.hex_c1.Def_WSubmissionThreeSumApspLangLibCopy
import Definitions.hex_8d.hex_b2.Def_WSubmissionThreeSumApspLangLibSeg
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
/-
Adapted from proof-factory/3sum-bound, commit
8af82141280754b0c46d3dacb926426265da6f99. Apache-2.0.
Global caller migration for weighted caches and the new rational type.
This source is a proof obligation until it has passed Lean checking.
-/

/-! The reporting input header loads physical survivor lengths and selects
both actual compact value arrays and actual compact hash arrays. -/
noncomputable section
namespace ThreeSum.LightWeightedGlobalCompactReporter
open Light TernaryMomentSchedule
open scoped BigOperators
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 500000
set_option maxRecDepth 24000

def body (pReporter : ℕ) : Stmt :=
  .set 12 (v 0) ;; .set 13 (M (v 2)) ;;
  .set 14 (v 3) ;; .set 15 (M (v 5)) ;;
  .set 31 (v 1) ;; .set 32 (M (v 2)) ;;
  .set 54 (v 4) ;; .set 55 (M (v 5)) ;;
  .call pReporter (LightWeightedSourceCountHost.callArgs 6 121) 0

def program {N : ℕ} (S : WeightedSourceCountExecutionFactory.Setup N) (H : ℕ) : Program :=
  LightWeightedGlobalMomentReporter.program S H ++
    [body ((LightWeightedGlobalMomentReporter.driver S H).length+4)]

def zeroCounts {N : ℕ} (S : WeightedSourceCountExecutionFactory.Setup N) :
    WeightedSourceCountExecutionFactory.Setup N :=
  {S with left := {S.left with NL := 0}, right := {S.right with NL := 0}}

def args {N : ℕ} (S : WeightedSourceCountExecutionFactory.Setup N)
    (originalA originalCount scratch valueB packedB lengthB valueC packedC lengthC matrix : ℕ) : List ℤ :=
  [(valueB : ℤ),packedB,lengthB,valueC,packedC,lengthC] ++
    LightWeightedGlobalMomentReporter.args (zeroCounts S) originalA originalCount scratch valueB valueC matrix

def time {N : ℕ} (S : WeightedSourceCountExecutionFactory.Setup N) (H : ℕ) : ℕ :=
  LightWeightedGlobalMomentReporter.time S H+200

theorem set_same_then {lim : Limits} {P : Program} {d T x : ℕ} {loc μ : ℕ → ℤ}
    {e : Expr} {s : Stmt} {Q : State → Prop}
    (h : Ends lim P d s ⟨loc,μ⟩ T Q) (he : e.Gives lim ⟨loc,μ⟩ (loc x)) :
    Ends lim P d (.set x e ;; s) ⟨loc,μ⟩ (T+(e.cost+1)) Q := by
  apply Ends.setValThen (loc x) (he := he) (hT := by omega)
  simpa only [Function.update_eq_self,Nat.add_sub_cancel] using h

variable {lim : Limits}

theorem meets {N H d originalA originalCount scratch valueB packedB lengthB valueC packedC lengthC matrix
      a b U W detectorU : ℕ}
    (S : WeightedSourceCountExecutionFactory.Setup N) (μ : ℕ → ℤ) (A B C : ℕ → ℤ) (position : ℕ → ℕ)
    (R : LightWeightedGlobalCertifiedMomentDriver.Resources S lim (d+2) valueB valueC matrix
      (2*H+1) a b U W μ B C)
    (hleftSrc : S.left.src = packedB) (hrightSrc : S.right.src = packedC)
    (hleftCount : μ lengthB = (S.left.NL : ℤ)) (hrightCount : μ lengthC = (S.right.NL : ℤ))
    (hlengthB : lengthB < lim.space) (hlengthC : lengthC < lim.space)
    (hAarray : originalA+originalCount ≤ matrix)
    (hmatrix : matrix+(2*H+1)*S.front.count ≤ scratch)
    (hspace : scratch+(2*H+1) ≤ lim.space)
    (hpositions : ∀ i < S.front.count, position i < originalCount)
    (hpositionRead : ∀ i < S.front.count, μ (S.front.records+3*i) = (position i : ℤ))
    (hAread : ∀ i < originalCount, μ (originalA+i) = A i)
    (hAabs : ∀ i < originalCount, |A i| ≤ (detectorU : ℤ))
    (hword : max (detectorU : ℤ) (LightMomentDeterminant.wordBound detectorU H) ≤ lim.word)
    (hsupport : ∀ i < S.front.count,
      (TernaryPairedSupport.physicalSupport (WeightedGlobalNativePairMoments.mode (S := S) (i := i) B C)).card ≤ H)
    (hmabs : ∀ i < S.front.count, ∀ k ≤ 2*H,
      |∑ p : WeightedGlobalNativePairMoments.Pair S i,
        WeightedGlobalNativePairMoments.mass S i p*WeightedGlobalNativePairMoments.mode B C p^k| ≤ (detectorU : ℤ)) :
    Meets lim (program S H) (LightWeightedGlobalMomentReporter.program S H).length d
      (args S originalA originalCount scratch valueB packedB lengthB valueC packedC lengthC matrix) μ
      (time S H)
      (fun r ν => r = (if ∃ i < S.front.count, ∃ p : WeightedGlobalNativePairMoments.Pair S i,
          WeightedGlobalNativePairMoments.mode B C p = A (position i) then 1 else 0 : ℤ) ∧ Kept μ ν matrix) := by
  let vals := args S originalA originalCount scratch valueB packedB lengthB valueC packedC lengthC matrix
  let idealVals := [(valueB : ℤ),packedB,lengthB,valueC,packedC,lengthC] ++
    LightWeightedGlobalMomentReporter.args S originalA originalCount scratch valueB valueC matrix
  let repArgs := LightWeightedGlobalMomentReporter.args S originalA originalCount scratch valueB valueC matrix
  have hlen : repArgs.length = 121 := by rfl
  have hreads : LightWeightedSourceCountHost.Reads (frame idealVals) 6 repArgs := by
    intro i hi
    change ([(valueB : ℤ),packedB,lengthB,valueC,packedC,lengthC]++repArgs).getD (6+i) 0 = _
    rw [List.getD_append_right _ _ _ _ (by simp)]
    simp
  have hr := (LightWeightedGlobalMomentReporter.meets (d := d+1) S μ A B C position R
    hAarray hmatrix hspace hpositions hpositionRead hAread hAabs hword hsupport hmabs).append
      [body ((LightWeightedGlobalMomentReporter.driver S H).length+4)]
  have hmem : (program S H)[(LightWeightedGlobalMomentReporter.program S H).length]? =
      some (body ((LightWeightedGlobalMomentReporter.driver S H).length+4)) := by simp [program]
  apply Meets.of_body hmem
  unfold body time
  have hd : d < lim.depth := by have := R.hd; omega
  have hcall : Ends lim (program S H) d
      (.call ((LightWeightedGlobalMomentReporter.driver S H).length+4)
        (LightWeightedSourceCountHost.callArgs 6 121) 0)
      ⟨frame idealVals,μ⟩ (LightWeightedGlobalMomentReporter.time S H+130)
      (fun σ => σ.loc 0 = (if ∃ i < S.front.count, ∃ p : WeightedGlobalNativePairMoments.Pair S i,
          WeightedGlobalNativePairMoments.mode B C p = A (position i) then 1 else 0 : ℤ) ∧ Kept μ σ.mem matrix) := by
    refine Ends.callLast hr ?_
      (ha := ⟨LightWeightedSourceCountHost.callArgs_safe _ _ _ _,
        LightWeightedSourceCountHost.callArgs_values _ _ _ _ _ hlen hreads⟩)
      (hd := hd) (hT := by rw [LightWeightedSourceCountHost.callArgs_cost]; omega)
    intro r ν h
    exact h
  (focus
    (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
    refine Ends.setToThen (valueB : ℤ) ?_ ?_ ?_
    on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, args,zeroCounts] <;> first | omega | (ring_nf; omega)) | omega | (simp [args,zeroCounts] <;> first | omega | (ring_nf; omega)))
    on_goal -1 => (focus
                    try have := Std.space_le (by assumption)
                    try have := Std.const_le (by assumption)
                    simp [Limits.Addr, abs_le, -abs_mul, args,zeroCounts] <;> omega)
    try with_unfolding_none refine Ends.skip ?_)
  (focus
    (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
    refine Ends.setToThen (S.left.NL : ℤ) ?_ ?_ ?_
    on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, args,zeroCounts,hleftCount] <;> first | omega | (ring_nf; omega)) | omega | (simp [args,zeroCounts,hleftCount] <;> first | omega | (ring_nf; omega)))
    on_goal -1 => (focus
                    try have := Std.space_le (by assumption)
                    try have := Std.const_le (by assumption)
                    simp [Limits.Addr, abs_le, -abs_mul, args,zeroCounts,hleftCount] <;> omega)
    try with_unfolding_none refine Ends.skip ?_)
  (focus
    (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
    refine Ends.setToThen (valueC : ℤ) ?_ ?_ ?_
    on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, args,zeroCounts] <;> first | omega | (ring_nf; omega)) | omega | (simp [args,zeroCounts] <;> first | omega | (ring_nf; omega)))
    on_goal -1 => (focus
                    try have := Std.space_le (by assumption)
                    try have := Std.const_le (by assumption)
                    simp [Limits.Addr, abs_le, -abs_mul, args,zeroCounts] <;> omega)
    try with_unfolding_none refine Ends.skip ?_)
  (focus
    (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
    refine Ends.setToThen (S.right.NL : ℤ) ?_ ?_ ?_
    on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, args,zeroCounts,hrightCount] <;> first | omega | (ring_nf; omega)) | omega | (simp [args,zeroCounts,hrightCount] <;> first | omega | (ring_nf; omega)))
    on_goal -1 => (focus
                    try have := Std.space_le (by assumption)
                    try have := Std.const_le (by assumption)
                    simp [Limits.Addr, abs_le, -abs_mul, args,zeroCounts,hrightCount] <;> omega)
    try with_unfolding_none refine Ends.skip ?_)
  (focus
    (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
    refine Ends.setToThen (packedB : ℤ) ?_ ?_ ?_
    on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, args,zeroCounts] <;> first | omega | (ring_nf; omega)) | omega | (simp [args,zeroCounts] <;> first | omega | (ring_nf; omega)))
    on_goal -1 => (focus
                    try have := Std.space_le (by assumption)
                    try have := Std.const_le (by assumption)
                    simp [Limits.Addr, abs_le, -abs_mul, args,zeroCounts] <;> omega)
    try with_unfolding_none refine Ends.skip ?_)
  (focus
    (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
    refine Ends.setToThen (S.left.NL : ℤ) ?_ ?_ ?_
    on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, args,zeroCounts,hleftCount] <;> first | omega | (ring_nf; omega)) | omega | (simp [args,zeroCounts,hleftCount] <;> first | omega | (ring_nf; omega)))
    on_goal -1 => (focus
                    try have := Std.space_le (by assumption)
                    try have := Std.const_le (by assumption)
                    simp [Limits.Addr, abs_le, -abs_mul, args,zeroCounts,hleftCount] <;> omega)
    try with_unfolding_none refine Ends.skip ?_)
  (focus
    (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
    refine Ends.setToThen (packedC : ℤ) ?_ ?_ ?_
    on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, args,zeroCounts] <;> first | omega | (ring_nf; omega)) | omega | (simp [args,zeroCounts] <;> first | omega | (ring_nf; omega)))
    on_goal -1 => (focus
                    try have := Std.space_le (by assumption)
                    try have := Std.const_le (by assumption)
                    simp [Limits.Addr, abs_le, -abs_mul, args,zeroCounts] <;> omega)
    try with_unfolding_none refine Ends.skip ?_)
  (focus
    (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
    refine Ends.setToThen (S.right.NL : ℤ) ?_ ?_ ?_
    on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, args,zeroCounts,hrightCount] <;> first | omega | (ring_nf; omega)) | omega | (simp [args,zeroCounts,hrightCount] <;> first | omega | (ring_nf; omega)))
    on_goal -1 => (focus
                    try have := Std.space_le (by assumption)
                    try have := Std.const_le (by assumption)
                    simp [Limits.Addr, abs_le, -abs_mul, args,zeroCounts,hrightCount] <;> omega)
    try with_unfolding_none refine Ends.skip ?_)
  let prepared := setLocal (setLocal (setLocal (setLocal (setLocal (setLocal (setLocal
    (setLocal vals 12 (valueB : ℤ)) 13 (S.left.NL : ℤ)) 14 (valueC : ℤ)) 15 (S.right.NL : ℤ))
    31 (packedB : ℤ)) 32 (S.left.NL : ℤ)) 54 (packedC : ℤ)) 55 (S.right.NL : ℤ)
  have hprepared : prepared = idealVals := by
    dsimp only [prepared,vals,idealVals,args]
    rw [←hleftSrc,←hrightSrc]
    rfl
  change Ends lim (program S H) d _ ⟨frame prepared,μ⟩ _ _
  rw [hprepared]
  exact hcall.mono (by simp [Expr.cost]) (by intro σ h; exact h)

end ThreeSum.LightWeightedGlobalCompactReporter
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/


