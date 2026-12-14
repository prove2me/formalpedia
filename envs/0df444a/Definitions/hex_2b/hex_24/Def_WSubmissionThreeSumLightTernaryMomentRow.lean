-- Prove2me | Definitions.hex_2b.hex_24.Def_WSubmissionThreeSumLightTernaryMomentRow
-- name    : WSubmissionThreeSumLightTernaryMomentRow
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-14T15:37:57.759994+00:00
-- url     : https://prove2.me/theorems/2b24a9f1-3075-5238-a6ac-af30f350ec6d
-- title:
--   W module Submission.ThreeSum.LightTernaryMomentRow
-- statement:
--   Deterministic integer 3SUM in O(n^1.9202794081847461) word-RAM time: a single word-RAM program decides 3SUM on every instance, and for every kappa its running time is O(n^r) with r = 19202794081847461/10^16 on inputs of polynomial magnitude, for all sufficiently large word sizes. The internal threshold is 1920279408184742288378697551909589122/10^36, strictly below the stated rational. mvp593/math 3sum.
-- source:
--   mvp593/math 3sum/publish (Apache-2.0; Wang Jiong-han weighted cache, c0ldzy17/floration ternary construction, Wharton/Bojnal; benchmark Alman-Vassilevska Williams via Anthropic). Lean v4.33.1 native. Internal exponent 1920279408184742288378697551909589122/10^36; mission specialization at 19202794081847461/10^16 by norm_num.

import Definitions.hex_8b.hex_4c.Def_WSubmissionThreeSumLightTernaryMomentGather
import Definitions.hex_89.hex_04.Def_WSubmissionThreeSumLightMomentZeroDetector
import Definitions.hex_e5.hex_c1.Def_WSubmissionThreeSumApspLangLibCopy
import Definitions.hex_8d.hex_b2.Def_WSubmissionThreeSumApspLangLibSeg
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

/-! One literal wanted record: original-A lookup, moment gather, exact detector. -/
noncomputable section
namespace ThreeSum.LightTernaryMomentRow
open Light FiniteMomentZeroDetector

def body (H pGather pDetector : ℕ) : Stmt :=
  .set 7 (M (v 0)) ;;
  .set 8 (M (v 1 +' v 7)) ;;
  .call pGather [v 3,v 4,v 5,v 6,k (2*H+1)] 9 ;;
  .call pDetector [v 6,v 8] 0

def time (H : ℕ) : ℕ := LightTernaryMomentGather.time (2*H+1)+
  LightMomentDeterminant.time (LightMomentZeroDetector.atoms H) H+100

structure Procs (H : ℕ) (P : Program) (pMain : ℕ) where
  pGather : ℕ
  pDetector : ℕ
  gather : P[pGather]?=some LightTernaryMomentGather.body
  detector : P[pDetector]?=some (LightMomentDeterminant.body (LightMomentZeroDetector.atoms H) H)
  main : P[pMain]?=some (body H pGather pDetector)

variable {lim : Limits} {P : Program} {d : ℕ}

theorem Procs.meets {H pMain : ℕ} (S : Procs H P pMain)
    {μ : ℕ→ℤ} {record originalA originalCount matrix count row scratch position U t : ℕ}
    (a : ℤ) (v w : Fin t→ℤ)
    (hw : (lim.space : ℤ)≤lim.word) (hd : d<lim.depth)
    (hr : row<count) (hpos : position<originalCount)
    (hrecord : record+3≤scratch) (hAarray : originalA+originalCount≤scratch)
    (hmatrix : matrix+(2*H+1)*count≤scratch) (hspace : scratch+(2*H+1)≤lim.space)
    (hposition : μ record=(position : ℤ)) (hAread : μ (originalA+position)=a)
    (ha : |a|≤(U : ℤ))
    (hword : max (U : ℤ) (LightMomentDeterminant.wordBound U H)≤lim.word)
    (hv : Function.Injective v) (hweights : ∀ s, w s≠0) (ht : t≤H)
    (hmabs : ∀ k≤2*H, |moment v w k|≤(U : ℤ))
    (hm : ∀ k≤2*H, μ (matrix+k*count+row)=moment v w k) :
    Meets lim P pMain d [record,originalA,originalCount,matrix,count,row,scratch] μ (time H)
      (fun r ν => r=(if ∃ s, v s=a then 1 else 0 : ℤ) ∧ Kept μ ν scratch) := by
  classical
  have hU : (U : ℤ)≤lim.word := (le_max_left _ _).trans hword
  have hdet : LightMomentDeterminant.wordBound (U : ℤ) H≤lim.word := (le_max_right _ _).trans hword
  have hb := abs_le.mp ha
  have hpword : (position : ℤ)≤lim.word := by
    have hh : position≤lim.space := by omega
    exact (Int.ofNat_le.mpr hh).trans hw
  apply Meets.of_body S.main
  unfold body time
  (focus
    (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
    refine Ends.setToThen (position : ℕ) ?_ ?_ ?_
    on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hposition,LightTernaryMomentGather.time,LightMomentDeterminant.time] <;> first | omega | (ring_nf; omega)) | omega | (simp [hposition,LightTernaryMomentGather.time,LightMomentDeterminant.time] <;> first | omega | (ring_nf; omega)))
    on_goal -1 => (focus
                    try have := Std.space_le (by assumption)
                    try have := Std.const_le (by assumption)
                    simp [Limits.Addr, abs_le, -abs_mul, hposition,LightTernaryMomentGather.time,LightMomentDeterminant.time] <;> omega)
    try with_unfolding_none refine Ends.skip ?_)
  (focus
    (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
    refine Ends.setToThen (a) ?_ ?_ ?_
    on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hAread,LightTernaryMomentGather.time,LightMomentDeterminant.time] <;> first | omega | (ring_nf; omega)) | omega | (simp [hAread,LightTernaryMomentGather.time,LightMomentDeterminant.time] <;> first | omega | (ring_nf; omega)))
    on_goal -1 => (focus
                    try have := Std.space_le (by assumption)
                    try have := Std.const_le (by assumption)
                    simp [Limits.Addr, abs_le, -abs_mul, hAread,LightTernaryMomentGather.time,LightMomentDeterminant.time] <;> omega)
    try with_unfolding_none refine Ends.skip ?_)
  (focus
    (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
    first | refine Ends.callToThen (LightTernaryMomentGather.meets (d := d+1) (μ := μ) (matrix := matrix) (count := count) (row := row) (scratch := scratch) (terms := 2*H+1) (U := U) S.gather (fun k => moment v w k) hw hr hmatrix hspace (fun k hk => hm k (by omega)) (fun k hk => hmabs k (by omega)) hU _ (by omega)) ?_ ?_ ?_ ?_ | refine Ends.callToThen (LightTernaryMomentGather.meets (d := d+1) (μ := μ) (matrix := matrix) (count := count) (row := row) (scratch := scratch) (terms := 2*H+1) (U := U) S.gather (fun k => moment v w k) hw hr hmatrix hspace (fun k hk => hm k (by omega)) (fun k hk => hmabs k (by omega)) hU) ?_ ?_ ?_ ?_
    on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, LightTernaryMomentGather.time,LightMomentDeterminant.time] <;> first | omega | (ring_nf; omega)) | omega | (simp [LightTernaryMomentGather.time,LightMomentDeterminant.time] <;> first | omega | (ring_nf; omega)))
    on_goal -1 => omega
    on_goal -1 => (focus
                    try have := Std.space_le (by assumption)
                    try have := Std.const_le (by assumption)
                    simp [Limits.Addr, abs_le, -abs_mul, LightTernaryMomentGather.time,LightMomentDeterminant.time] <;> omega)
    on_goal -1 => (rintro r ν ⟨hgather,hkeep⟩ <;> try with_unfolding_none refine Ends.skip ?_))
  have hread : ∀ k≤2*H, ν (scratch+k)=moment v w k := fun k hk => hgather k (by omega)
  have hbound : ∀ k≤2*H, |ν (scratch+k)|≤(U : ℤ) := by
    intro k hk
    rw [hread k hk]
    exact hmabs k hk
  (focus
    (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
    first | refine Ends.callToThen (LightMomentZeroDetector.meets H scratch a ν v w hv hweights ht S.detector hspace hw (U : ℤ) (Int.natCast_nonneg U) ha hdet hbound hread _ (by omega)) ?_ ?_ ?_ ?_ | refine Ends.callToThen (LightMomentZeroDetector.meets H scratch a ν v w hv hweights ht S.detector hspace hw (U : ℤ) (Int.natCast_nonneg U) ha hdet hbound hread) ?_ ?_ ?_ ?_
    on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, LightTernaryMomentGather.time,LightMomentDeterminant.time] <;> first | omega | (ring_nf; omega)) | omega | (simp [LightTernaryMomentGather.time,LightMomentDeterminant.time] <;> first | omega | (ring_nf; omega)))
    on_goal -1 => omega
    on_goal -1 => (focus
                    try have := Std.space_le (by assumption)
                    try have := Std.const_le (by assumption)
                    simp [Limits.Addr, abs_le, -abs_mul, LightTernaryMomentGather.time,LightMomentDeterminant.time] <;> omega)
    on_goal -1 => (rintro flag ξ ⟨hflag,hmem⟩ <;> try with_unfolding_none refine Ends.skip ?_))
  subst ξ
  refine ⟨?_,?_⟩
  · exact hflag
  · intro i hi
    exact hkeep i (Or.inl hi)

def program (H : ℕ) : Program :=
  [body H 1 2,LightTernaryMomentGather.body,
    LightMomentDeterminant.body (LightMomentZeroDetector.atoms H) H]

def procs (H : ℕ) : Procs H (program H) 0 := ⟨1,2,rfl,rfl,rfl⟩

end ThreeSum.LightTernaryMomentRow
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/


