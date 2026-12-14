-- Prove2me | Definitions.hex_5a.hex_42.Def_WSubmissionThreeSumLightTernaryBudgetStep
-- name    : WSubmissionThreeSumLightTernaryBudgetStep
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-14T15:30:58.979475+00:00
-- url     : https://prove2.me/theorems/5a42acf3-bb2b-5798-89ed-7db7b50103ef
-- title:
--   W module Submission.ThreeSum.LightTernaryBudgetStep
-- statement:
--   Deterministic integer 3SUM in O(n^1.9202794081847461) word-RAM time: a single word-RAM program decides 3SUM on every instance, and for every kappa its running time is O(n^r) with r = 19202794081847461/10^16 on inputs of polynomial magnitude, for all sufficiently large word sizes. The internal threshold is 1920279408184742288378697551909589122/10^36, strictly below the stated rational. mvp593/math 3sum.
-- source:
--   mvp593/math 3sum/publish (Apache-2.0; Wang Jiong-han weighted cache, c0ldzy17/floration ternary construction, Wharton/Bojnal; benchmark Alman-Vassilevska Williams via Anthropic). Lean v4.33.1 native. Internal exponent 1920279408184742288378697551909589122/10^36; mission specialization at 19202794081847461/10^16 by norm_num.

import Definitions.hex_fe.hex_42.Def_WSubmissionThreeSumLightArray
import Definitions.hex_e5.hex_c1.Def_WSubmissionThreeSumApspLangLibCopy
import Definitions.hex_8d.hex_b2.Def_WSubmissionThreeSumApspLangLibSeg
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

namespace ThreeSum.LightTernaryBudgetStep
open Light
set_option maxHeartbeats 3000000

/-- Six consecutive stored selector denominators and thresholds. -/
def body : Stmt :=
  .set 5 (M (v 0) *' v 1) ;;
  .set 6 (M (v 0 +' k 1) *' v 1) ;;
  .set 7 (M (v 0 +' k 2) *' v 2) ;;
  .set 8 (M (v 0 +' k 3) *' k 9) ;;
  .set 9 (M (v 0 +' k 4) *' k 9) ;;
  .set 10 (M (v 0 +' k 5) *' v 3 *' v 4) ;;
  .store (v 0) (v 5) ;;
  .store (v 0 +' k 1) (v 6) ;;
  .store (v 0 +' k 2) (v 7) ;;
  .store (v 0 +' k 3) (v 8) ;;
  .store (v 0 +' k 4) (v 9) ;;
  .store (v 0 +' k 5) (v 10) ;;
  .set 0 (k 0)

def oldValues (xB xC xP tB tC tP : ℕ) : List ℤ := [xB,xC,xP,tB,tC,tP]
def nextValues (p a b s xB xC xP tB tC tP : ℕ) : List ℤ :=
  [xB*p,xC*p,xP*a,tB*9,tC*9,tP*b*s]

def changed (μ : ℕ→ ℤ) (base p a b s xB xC xP tB tC tP : ℕ) : ℕ→ ℤ :=
  Function.update (Function.update (Function.update (Function.update
    (Function.update (Function.update μ base (xB*p)) (base+1) (xC*p))
      (base+2) (xP*a)) (base+3) (tB*9)) (base+4) (tC*9)) (base+5) (tP*b*s)

theorem meets {lim : Limits} {P : Program} {main d base p a b s xB xC xP tB tC tP : ℕ}
    (hmain : P[main]?=some body) (μ : ℕ→ ℤ)
    (hw : (lim.space:ℤ)≤lim.word) (h9 : (9:ℤ)≤lim.word) (hspace : base+6≤lim.space)
    (hread : Seg μ base (oldValues xB xC xP tB tC tP))
    (hnext : ∀ x∈nextValues p a b s xB xC xP tB tC tP, x≤lim.word)
    (hmid : ((tP*b:ℕ):ℤ)≤lim.word) :
    Meets lim P main d [base,p,a,b,s] μ 250
      (fun r ν=>r=0 ∧ ν=changed μ base p a b s xB xC xP tB tC tP) := by
  have hxB : μ base=(xB:ℤ) := by simpa [oldValues] using hread 0 (by simp [oldValues])
  have hxC : μ (base+1)=(xC:ℤ) := by simpa [oldValues] using hread 1 (by simp [oldValues])
  have hxP : μ (base+2)=(xP:ℤ) := by simpa [oldValues] using hread 2 (by simp [oldValues])
  have htB : μ (base+3)=(tB:ℤ) := by simpa [oldValues] using hread 3 (by simp [oldValues])
  have htC : μ (base+4)=(tC:ℤ) := by simpa [oldValues] using hread 4 (by simp [oldValues])
  have htP : μ (base+5)=(tP:ℤ) := by simpa [oldValues] using hread 5 (by simp [oldValues])
  have haddr (i : ℕ) : ((base:ℤ)+(i:ℤ)).toNat=base+i := by omega
  have ha1 : ((base:ℤ)+1).toNat=base+1 := by omega
  have ha2 : ((base:ℤ)+2).toNat=base+2 := by omega
  have ha3 : ((base:ℤ)+3).toNat=base+3 := by omega
  have ha4 : ((base:ℤ)+4).toNat=base+4 := by omega
  have ha5 : ((base:ℤ)+5).toNat=base+5 := by omega
  have hb := hnext (xB*p) (by simp [nextValues])
  have hc := hnext (xC*p) (by simp [nextValues])
  have hp := hnext (xP*a) (by simp [nextValues])
  have htb := hnext (tB*9) (by simp [nextValues])
  have htc := hnext (tC*9) (by simp [nextValues])
  have htp := hnext (tP*b*s) (by simp [nextValues])
  have hnB : (0:ℤ)≤(xB:ℤ)*(p:ℤ) := by positivity
  have hnC : (0:ℤ)≤(xC:ℤ)*(p:ℤ) := by positivity
  have hnP : (0:ℤ)≤(xP:ℤ)*(a:ℤ) := by positivity
  have hnT : (0:ℤ)≤(tP:ℤ)*(b:ℤ)*(s:ℤ) := by positivity
  apply Meets.of_body hmain
  unfold body
  (focus
    (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
    refine Ends.setToThen (xB*p:ℕ) ?_ ?_ ?_
    on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hxB,haddr] <;> first | omega | (ring_nf; omega)) | omega | (simp [hxB,haddr] <;> first | omega | (ring_nf; omega)))
    on_goal -1 => (focus
                    try have := Std.space_le (by assumption)
                    try have := Std.const_le (by assumption)
                    simp [Limits.Addr, abs_le, -abs_mul, hxB,haddr] <;> omega)
    try with_unfolding_none refine Ends.skip ?_)
  (focus
    (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
    refine Ends.setToThen (xC*p:ℕ) ?_ ?_ ?_
    on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hxC,ha1] <;> first | omega | (ring_nf; omega)) | omega | (simp [hxC,ha1] <;> first | omega | (ring_nf; omega)))
    on_goal -1 => (focus
                    try have := Std.space_le (by assumption)
                    try have := Std.const_le (by assumption)
                    simp [Limits.Addr, abs_le, -abs_mul, hxC,ha1] <;> omega)
    try with_unfolding_none refine Ends.skip ?_)
  (focus
    (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
    refine Ends.setToThen (xP*a:ℕ) ?_ ?_ ?_
    on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hxP,ha2] <;> first | omega | (ring_nf; omega)) | omega | (simp [hxP,ha2] <;> first | omega | (ring_nf; omega)))
    on_goal -1 => (focus
                    try have := Std.space_le (by assumption)
                    try have := Std.const_le (by assumption)
                    simp [Limits.Addr, abs_le, -abs_mul, hxP,ha2] <;> omega)
    try with_unfolding_none refine Ends.skip ?_)
  (focus
    (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
    refine Ends.setToThen (tB*9:ℕ) ?_ ?_ ?_
    on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, htB,ha3] <;> first | omega | (ring_nf; omega)) | omega | (simp [htB,ha3] <;> first | omega | (ring_nf; omega)))
    on_goal -1 => (focus
                    try have := Std.space_le (by assumption)
                    try have := Std.const_le (by assumption)
                    simp [Limits.Addr, abs_le, -abs_mul, htB,ha3] <;> omega)
    try with_unfolding_none refine Ends.skip ?_)
  (focus
    (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
    refine Ends.setToThen (tC*9:ℕ) ?_ ?_ ?_
    on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, htC,ha4] <;> first | omega | (ring_nf; omega)) | omega | (simp [htC,ha4] <;> first | omega | (ring_nf; omega)))
    on_goal -1 => (focus
                    try have := Std.space_le (by assumption)
                    try have := Std.const_le (by assumption)
                    simp [Limits.Addr, abs_le, -abs_mul, htC,ha4] <;> omega)
    try with_unfolding_none refine Ends.skip ?_)
  (focus
    (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
    refine Ends.setToThen (tP*b*s:ℕ) ?_ ?_ ?_
    on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, htP,ha5] <;> first | omega | (ring_nf; omega)) | omega | (simp [htP,ha5] <;> first | omega | (ring_nf; omega)))
    on_goal -1 => (focus
                    try have := Std.space_le (by assumption)
                    try have := Std.const_le (by assumption)
                    simp [Limits.Addr, abs_le, -abs_mul, htP,ha5] <;> omega)
    try with_unfolding_none refine Ends.skip ?_)
  (focus
    (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
    refine Ends.storeToThen (base) (xB*p:ℕ) ?_ ?_ ?_
    on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] <;> first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega)))
    on_goal -1 => (focus
                    try have := Std.space_le (by assumption)
                    try have := Std.const_le (by assumption)
                    simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
    try with_unfolding_none refine Ends.skip ?_)
  (focus
    (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
    refine Ends.storeToThen (base+1) (xC*p:ℕ) ?_ ?_ ?_
    on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] <;> first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega)))
    on_goal -1 => (focus
                    try have := Std.space_le (by assumption)
                    try have := Std.const_le (by assumption)
                    simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
    try with_unfolding_none refine Ends.skip ?_)
  (focus
    (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
    refine Ends.storeToThen (base+2) (xP*a:ℕ) ?_ ?_ ?_
    on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] <;> first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega)))
    on_goal -1 => (focus
                    try have := Std.space_le (by assumption)
                    try have := Std.const_le (by assumption)
                    simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
    try with_unfolding_none refine Ends.skip ?_)
  (focus
    (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
    refine Ends.storeToThen (base+3) (tB*9:ℕ) ?_ ?_ ?_
    on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] <;> first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega)))
    on_goal -1 => (focus
                    try have := Std.space_le (by assumption)
                    try have := Std.const_le (by assumption)
                    simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
    try with_unfolding_none refine Ends.skip ?_)
  (focus
    (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
    refine Ends.storeToThen (base+4) (tC*9:ℕ) ?_ ?_ ?_
    on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] <;> first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega)))
    on_goal -1 => (focus
                    try have := Std.space_le (by assumption)
                    try have := Std.const_le (by assumption)
                    simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
    try with_unfolding_none refine Ends.skip ?_)
  (focus
    (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
    refine Ends.storeToThen (base+5) (tP*b*s:ℕ) ?_ ?_ ?_
    on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] <;> first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega)))
    on_goal -1 => (focus
                    try have := Std.space_le (by assumption)
                    try have := Std.const_le (by assumption)
                    simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
    try with_unfolding_none refine Ends.skip ?_)
  (focus
    (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
    refine Ends.setToThen (0:ℕ) ?_ ?_ ?_
    on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] <;> first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega)))
    on_goal -1 => (focus
                    try have := Std.space_le (by assumption)
                    try have := Std.const_le (by assumption)
                    simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
    try with_unfolding_none refine Ends.skip ?_)
  exact ⟨by simp, rfl⟩

theorem changed_seg (μ : ℕ→ ℤ) (base p a b s xB xC xP tB tC tP : ℕ) :
    Seg (changed μ base p a b s xB xC xP tB tC tP) base
      (nextValues p a b s xB xC xP tB tC tP) := by
  intro i hi
  simp only [nextValues,List.length_cons,List.length_nil] at hi
  have he : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 := by omega
  rcases he with rfl|rfl|rfl|rfl|rfl|rfl <;> simp [changed,nextValues]

theorem changed_outside (μ : ℕ→ ℤ) (base p a b s xB xC xP tB tC tP : ℕ) :
    SameOutside μ (changed μ base p a b s xB xC xP tB tC tP) base 6 := by
  intro i hi
  have h0 : i≠base := by omega
  have h1 : i≠base+1 := by omega
  have h2 : i≠base+2 := by omega
  have h3 : i≠base+3 := by omega
  have h4 : i≠base+4 := by omega
  have h5 : i≠base+5 := by omega
  simp [changed,Function.update_of_ne,h0,h1,h2,h3,h4,h5]

theorem nextValues_budget (p a b s j N U : ℕ) :
    nextValues p a b s (p^j) (p^j) (a^j) (9^j*N) (9^j*N) (U*(b*s)^j)=
      oldValues (p^(j+1)) (p^(j+1)) (a^(j+1)) (9^(j+1)*N) (9^(j+1)*N) (U*(b*s)^(j+1)) := by
  simp only [nextValues,oldValues,pow_succ,Nat.cast_mul,Nat.cast_pow,List.cons.injEq]
  repeat' constructor
  all_goals ring

end ThreeSum.LightTernaryBudgetStep
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/


