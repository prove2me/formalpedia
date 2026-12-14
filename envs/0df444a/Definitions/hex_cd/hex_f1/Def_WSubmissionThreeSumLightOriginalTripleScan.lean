-- Prove2me | Definitions.hex_cd.hex_f1.Def_WSubmissionThreeSumLightOriginalTripleScan
-- name    : WSubmissionThreeSumLightOriginalTripleScan
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-14T20:26:41.562105+00:00
-- url     : https://prove2.me/theorems/cdf19502-73be-5c8b-836b-f80d7fd6f0fe
-- title:
--   W module Submission.ThreeSum.LightOriginalTripleScan
-- statement:
--   Deterministic integer 3SUM in O(n^1.9202794081847461) word-RAM time: a single word-RAM program decides 3SUM on every instance, and for every kappa its running time is O(n^r) with r = 19202794081847461/10^16 on inputs of polynomial magnitude, for all sufficiently large word sizes. The internal threshold is 1920279408184742288378697551909589122/10^36, strictly below the stated rational. mvp593/math 3sum.
-- source:
--   mvp593/math 3sum/publish (Apache-2.0; Wang Jiong-han weighted cache, c0ldzy17/floration ternary construction, Wharton/Bojnal; benchmark Alman-Vassilevska Williams via Anthropic). Lean v4.33.1 native. Internal exponent 1920279408184742288378697551909589122/10^36; mission specialization at 19202794081847461/10^16 by norm_num.

import Definitions.hex_47.hex_bc.Def_WSubmissionThreeSumLightOriginalTripleRow
import Definitions.hex_6a.hex_7b.Def_WSubmissionThreeSumApspLangRegions
import Definitions.hex_ba.hex_ac.Def_WSubmissionThreeSumApspLangTactics
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

/-! # Execute the exact finite fallback scan over original triples -/

namespace ThreeSum.LightOriginalTripleScan

open Light BruteTripleIndex

set_option maxHeartbeats 1400000
set_option maxRecDepth 10000

def body (pSelf pRow : ℕ) : Stmt :=
  .ite (k 0 <' v 2)
    (.call pSelf [v 0,v 1,v 2 -' k 1] 3 ;;
      .call pRow [v 0,v 1,v 2 -' k 1] 4 ;;
      .ite (k 0 <' v 3 +' v 4) (.set 0 (k 1)) (.set 0 (k 0)))
    (.set 0 (k 0))

def time (n t : ℕ) : ℕ := t*(LightOriginalTripleRow.time n+150)+50

variable {lim : Limits} {P : Program}

theorem meets {pMain pRow pDivide src n t U d : ℕ} (x : Fin n → ℤ) (μ : ℕ → ℤ)
    (hp : P[pMain]?=some (body pMain pRow))
    (hrow : P[pRow]?=some (LightOriginalTripleRow.body pDivide))
    (hdivide : P[pDivide]?=some LightSmallDivide.body)
    (hn : 0 < n) (ht : t ≤ n^3)
    (hw : (lim.space : ℤ) ≤ lim.word) (hspace : src+n ≤ lim.space)
    (hword : (LightOriginalTripleRow.word n U : ℤ) ≤ lim.word)
    (hd : d+t+2 ≤ lim.depth)
    (hread : ∀ i : Fin n, μ (src+i.val)=x i) (hbound : ∀ i, |x i| ≤ (U : ℤ)) :
    Meets lim P pMain d [src,n,t] μ (time n t)
      (fun result ν => (result=0 ∨ result=1) ∧ (result=1 ↔ Hit x hn t) ∧ ν=μ) := by
  have htwo : (2 : ℤ) ≤ lim.word :=
    (Int.ofNat_le.mpr (show (2 : ℕ) ≤ LightOriginalTripleRow.word n U by
      unfold LightOriginalTripleRow.word; omega)).trans hword
  have hcube : ((n^3 : ℕ) : ℤ) ≤ lim.word :=
    (Int.ofNat_le.mpr (show n^3 ≤ LightOriginalTripleRow.word n U by
      unfold LightOriginalTripleRow.word; omega)).trans hword
  induction t generalizing d with
  | zero =>
      apply Meets.of_body hp
      unfold body time
      (focus
        (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
        refine Ends.iteIffThen ((0 : ℤ)<0) (fun hbad => ?_) (fun hno => ?_) ?_ ?_
        on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] <;> first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega)))
        on_goal -1 => (focus
                        try have := Std.space_le (by assumption)
                        try have := Std.const_le (by assumption)
                        simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
        all_goals (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_))
      · omega
      · (focus
        (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
        refine Ends.setToThen (0 : ℕ) ?_ ?_ ?_
        on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] <;> first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega)))
        on_goal -1 => (focus
                        try have := Std.space_le (by assumption)
                        try have := Std.const_le (by assumption)
                        simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
        try with_unfolding_none refine Ends.skip ?_)
        exact ⟨by simp,by simp [hit_zero],rfl⟩
  | succ t ih =>
      have ht' : t < n^3 := by omega
      apply Meets.of_body hp
      unfold body time
      (focus
        (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
        refine Ends.iteIffThen ((0 : ℤ)<((t+1 : ℕ) : ℤ)) (fun hyes => ?_) (fun hbad => ?_) ?_ ?_
        on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, LightOriginalTripleRow.time] <;> first | omega | (ring_nf; omega)) | omega | (simp [LightOriginalTripleRow.time] <;> first | omega | (ring_nf; omega)))
        on_goal -1 => (focus
                        try have := Std.space_le (by assumption)
                        try have := Std.const_le (by assumption)
                        simp [Limits.Addr, abs_le, -abs_mul, LightOriginalTripleRow.time] <;> omega)
        all_goals (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_))
      · have hrec := ih (d := d+1) (by omega) (by omega)
        (focus
          (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
          first | refine Ends.callToThen (hrec _ (by omega)) ?_ ?_ ?_ ?_ | refine Ends.callToThen (hrec) ?_ ?_ ?_ ?_
          on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, time,LightOriginalTripleRow.time] <;> first | omega | (ring_nf; omega)) | omega | (simp [time,LightOriginalTripleRow.time] <;> first | omega | (ring_nf; omega)))
          on_goal -1 => omega
          on_goal -1 => (focus
                          try have := Std.space_le (by assumption)
                          try have := Std.const_le (by assumption)
                          simp [Limits.Addr, abs_le, -abs_mul, time,LightOriginalTripleRow.time] <;> omega)
          on_goal -1 => (rintro prev ν₁ ⟨hprevBool,hprev,hν₁⟩ <;> try with_unfolding_none refine Ends.skip ?_))
        subst ν₁
        have hcall := LightOriginalTripleRow.meets (d := d+1) x μ hrow hdivide hn ht'
          hw hspace hword (by omega) hread hbound
        (focus
          (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
          first | refine Ends.callToThen (hcall _ (by omega)) ?_ ?_ ?_ ?_ | refine Ends.callToThen (hcall) ?_ ?_ ?_ ?_
          on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, time,LightOriginalTripleRow.time] <;> first | omega | (ring_nf; omega)) | omega | (simp [time,LightOriginalTripleRow.time] <;> first | omega | (ring_nf; omega)))
          on_goal -1 => omega
          on_goal -1 => (focus
                          try have := Std.space_le (by assumption)
                          try have := Std.const_le (by assumption)
                          simp [Limits.Addr, abs_le, -abs_mul, time,LightOriginalTripleRow.time] <;> omega)
          on_goal -1 => (rintro found ν₂ ⟨hfoundBool,hfound,hν₂⟩ <;> try with_unfolding_none refine Ends.skip ?_))
        subst ν₂
        have hpRange : 0 ≤ prev ∧ prev ≤ 1 := by rcases hprevBool with hh | hh <;> omega
        have hfRange : 0 ≤ found ∧ found ≤ 1 := by rcases hfoundBool with hh | hh <;> omega
        have hsum : (0 : ℤ)<prev+found ↔ Hit x hn (t+1) := by
          rw [hit_succ x hn ht',show (0 : ℤ)<prev+found ↔ prev=1 ∨ found=1 by omega,hprev,hfound]
        (focus
          (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
          refine Ends.iteIffThen ((0 : ℤ)<prev+found) (fun hhit => ?_) (fun hmiss => ?_) ?_ ?_
          on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, time,LightOriginalTripleRow.time] <;> first | omega | (ring_nf; omega)) | omega | (simp [time,LightOriginalTripleRow.time] <;> first | omega | (ring_nf; omega)))
          on_goal -1 => (focus
                          try have := Std.space_le (by assumption)
                          try have := Std.const_le (by assumption)
                          simp [Limits.Addr, abs_le, -abs_mul, time,LightOriginalTripleRow.time] <;> omega)
          all_goals (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_))
        · have hh := hsum.mp hhit
          (focus
            (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
            refine Ends.setToThen (1 : ℕ) ?_ ?_ ?_
            on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, time,LightOriginalTripleRow.time] <;> first | omega | (ring_nf; omega)) | omega | (simp [time,LightOriginalTripleRow.time] <;> first | omega | (ring_nf; omega)))
            on_goal -1 => (focus
                            try have := Std.space_le (by assumption)
                            try have := Std.const_le (by assumption)
                            simp [Limits.Addr, abs_le, -abs_mul, time,LightOriginalTripleRow.time] <;> omega)
            try with_unfolding_none refine Ends.skip ?_)
          exact ⟨by simp,by simpa using hh,rfl⟩
        · have hh : ¬ Hit x hn (t+1) := fun h => hmiss (hsum.mpr h)
          (focus
            (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
            refine Ends.setToThen (0 : ℕ) ?_ ?_ ?_
            on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, time,LightOriginalTripleRow.time] <;> first | omega | (ring_nf; omega)) | omega | (simp [time,LightOriginalTripleRow.time] <;> first | omega | (ring_nf; omega)))
            on_goal -1 => (focus
                            try have := Std.space_le (by assumption)
                            try have := Std.const_le (by assumption)
                            simp [Limits.Addr, abs_le, -abs_mul, time,LightOriginalTripleRow.time] <;> omega)
            try with_unfolding_none refine Ends.skip ?_)
          exact ⟨by simp,by simp [hh],rfl⟩
      · omega

def program : Program := LightOriginalTripleRow.program ++ [body 2 0]

end ThreeSum.LightOriginalTripleScan
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/


