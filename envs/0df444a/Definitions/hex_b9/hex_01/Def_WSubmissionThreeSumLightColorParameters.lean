-- Prove2me | Definitions.hex_b9.hex_01.Def_WSubmissionThreeSumLightColorParameters
-- name    : WSubmissionThreeSumLightColorParameters
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-14T14:28:34.15135+00:00
-- url     : https://prove2.me/theorems/b901a302-fa18-5b85-b67f-1f42a20bd611
-- title:
--   W module Submission.ThreeSum.LightColorParameters
-- statement:
--   Deterministic integer 3SUM in O(n^1.9202794081847461) word-RAM time: a single word-RAM program decides 3SUM on every instance, and for every kappa its running time is O(n^r) with r = 19202794081847461/10^16 on inputs of polynomial magnitude, for all sufficiently large word sizes. The internal threshold is 1920279408184742288378697551909589122/10^36, strictly below the stated rational. mvp593/math 3sum.
-- source:
--   mvp593/math 3sum/publish (Apache-2.0; Wang Jiong-han weighted cache, c0ldzy17/floration ternary construction, Wharton/Bojnal; benchmark Alman-Vassilevska Williams via Anthropic). Lean v4.33.1 native. Internal exponent 1920279408184742288378697551909589122/10^36; mission specialization at 19202794081847461/10^16 by norm_num.

import Definitions.hex_8d.hex_aa.Def_WSubmissionThreeSumColorParameters
import Definitions.hex_f3.hex_58.Def_WSubmissionThreeSumLightSmallDivide
import Definitions.hex_fe.hex_42.Def_WSubmissionThreeSumLightArray
import Mathlib.Tactic.IntervalCases
import Definitions.hex_e5.hex_c1.Def_WSubmissionThreeSumApspLangLibCopy
import Definitions.hex_8d.hex_b2.Def_WSubmissionThreeSumApspLangLibSeg
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

/-!
# Execute one coloring-parameter slot

Five exact scalar divisions recover the two binary coordinates and four
ternary colors. Only six output cells are written, so the outer color loop
can reuse this record. The complete family has only polynomially many slots
in the binary index width.
-/

namespace ThreeSum.LightColorParameters

open Light ColorParameters

set_option maxHeartbeats 1600000
set_option maxRecDepth 9000

def body (pDivide : ℕ) : Stmt :=
  .call pDivide [v 1,k 3] 3 ;;
  .call pDivide [v 3,k 3] 4 ;;
  .call pDivide [v 4,k 3] 5 ;;
  .call pDivide [v 5,k 3] 6 ;;
  .call pDivide [v 6,v 0] 7 ;;
  .set 8 (v 6 -' v 7 *' v 0) ;;
  .set 9 (v 5 -' v 6 *' k 3) ;;
  .set 10 (v 4 -' v 5 *' k 3) ;;
  .set 11 (v 3 -' v 4 *' k 3) ;;
  .set 12 (v 1 -' v 3 *' k 3) ;;
  .store (v 2) (v 7) ;;
  .store (v 2 +' k 1) (v 8) ;;
  .store (v 2 +' k 2) (v 9) ;;
  .store (v 2 +' k 3) (v 10) ;;
  .store (v 2 +' k 4) (v 11) ;;
  .store (v 2 +' k 5) (v 12) ;;
  .set 0 (v 2)

def time (t : ℕ) : ℕ := 100*t+2000

theorem remainder (a b : ℕ) :
    (a : ℤ)-((a/b : ℕ) : ℤ)*(b : ℤ)=((a%b : ℕ) : ℤ) := by
  have hh : (a/b)*b+a%b=a := by simpa only [Nat.mul_comm] using Nat.div_add_mod a b
  have hz : ((a/b : ℕ) : ℤ)*(b : ℤ)+((a%b : ℕ) : ℤ)=(a : ℤ) := by exact_mod_cast hh
  omega

variable {lim : Limits} {P : Program} {d W t free : ℕ} {μ : ℕ → ℤ}

theorem meets {pMain pDivide : ℕ} (hp : P[pMain]?=some (body pDivide))
    (hdiv : P[pDivide]?=some LightSmallDivide.body)
    (hw : (lim.space : ℤ) ≤ lim.word) (hspace : free+6 ≤ lim.space)
    (hword : ((t+W+10 : ℕ) : ℤ) ≤ lim.word) (hd : d < lim.depth) :
    Meets lim P pMain d [W,t,free] μ (time t)
      (fun result ν => result=(free : ℤ) ∧ Seg ν free (data W t) ∧ SameOutside μ ν free 6) := by
  have hq3 : t/3 ≤ t := Nat.div_le_self _ _
  have hq9 : t/9 ≤ t := Nat.div_le_self _ _
  have hq27 : t/27 ≤ t := Nat.div_le_self _ _
  have hq81 : t/81 ≤ t := Nat.div_le_self _ _
  have hiLe : t/81/W ≤ t := (Nat.div_le_self _ _).trans hq81
  have call (a b : ℕ) (ha : a ≤ t) (hb : b ≤ W+3) :
      Meets lim P pDivide (d+1) [a,b] μ (20*t+40)
        (fun result ν => result=((a/b : ℕ) : ℤ) ∧ ν=μ) :=
    (LightSmallDivide.meets hdiv μ ((Int.ofNat_le.mpr (by omega)).trans hword)).mono_time
      ((LightSmallDivide.time_bound a b).trans (by omega))
  have prodFit (a b : ℕ) (ha : a ≤ t) :
      ((a/b : ℕ) : ℤ)*(b : ℤ) ≤ lim.word := by
    have hh := (Nat.div_mul_le_self a b).trans ha
    have hh' : ((a/b : ℕ) : ℤ)*(b : ℤ) ≤ (t : ℤ) := by exact_mod_cast hh
    omega
  have hprodW := prodFit (t/81) W hq81
  have hprod3 := prodFit t 3 le_rfl
  have hprod9 := prodFit (t/3) 3 hq3
  have hprod27 := prodFit (t/9) 3 hq9
  have hprod81 := prodFit (t/27) 3 hq27
  have hremW := remainder (t/81) W
  have hrem3 := remainder t 3
  have hrem9 := remainder (t/3) 3
  have hrem27 := remainder (t/9) 3
  have hrem81 := remainder (t/27) 3
  norm_num only [Nat.div_div_eq_div_mul] at hprod9 hprod27 hprod81 hrem9 hrem27 hrem81
  have hnW : (0 : ℤ) ≤ ((t/81/W : ℕ) : ℤ)*(W : ℤ) := by positivity
  have hn3 : (0 : ℤ) ≤ ((t/3 : ℕ) : ℤ)*3 := by positivity
  have hn9 : (0 : ℤ) ≤ ((t/9 : ℕ) : ℤ)*3 := by positivity
  have hn27 : (0 : ℤ) ≤ ((t/27 : ℕ) : ℤ)*3 := by positivity
  have hn81 : (0 : ℤ) ≤ ((t/81 : ℕ) : ℤ)*3 := by positivity
  have hprodWI : (t : ℤ)/81/(W : ℤ)*(W : ℤ) ≤ lim.word := by
    simpa only [Int.natCast_ediv,Nat.cast_ofNat] using hprodW
  have hnWI : (0 : ℤ) ≤ (t : ℤ)/81/(W : ℤ)*(W : ℤ) := by
    exact mul_nonneg (Int.ediv_nonneg
      (Int.ediv_nonneg (Int.natCast_nonneg _) (by decide)) (Int.natCast_nonneg _))
      (Int.natCast_nonneg _)
  have hremWI : (t : ℤ)/81-(t : ℤ)/81/(W : ℤ)*(W : ℤ)=(t : ℤ)/81%(W : ℤ) := by
    simpa only [Int.natCast_ediv,Int.natCast_emod,Nat.cast_ofNat] using hremW
  apply Meets.of_body hp
  unfold body time
  (focus
    (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
    first | refine Ends.callToThen (call t 3 le_rfl (by omega) _ (by omega)) ?_ ?_ ?_ ?_ | refine Ends.callToThen (call t 3 le_rfl (by omega)) ?_ ?_ ?_ ?_
    on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] <;> first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega)))
    on_goal -1 => omega
    on_goal -1 => (focus
                    try have := Std.space_le (by assumption)
                    try have := Std.const_le (by assumption)
                    simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
    on_goal -1 => (rintro q3 μ₁ ⟨hq3',hμ₁⟩ <;> try with_unfolding_none refine Ends.skip ?_))
  subst μ₁
  (focus
    (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
    first | refine Ends.callToThen (call (t/3) 3 hq3 (by omega) _ (by omega)) ?_ ?_ ?_ ?_ | refine Ends.callToThen (call (t/3) 3 hq3 (by omega)) ?_ ?_ ?_ ?_
    on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hq3'] <;> first | omega | (ring_nf; omega)) | omega | (simp [hq3'] <;> first | omega | (ring_nf; omega)))
    on_goal -1 => omega
    on_goal -1 => (focus
                    try have := Std.space_le (by assumption)
                    try have := Std.const_le (by assumption)
                    simp [Limits.Addr, abs_le, -abs_mul, hq3'] <;> omega)
    on_goal -1 => (rintro q9 μ₂ ⟨hq9',hμ₂⟩ <;> try with_unfolding_none refine Ends.skip ?_))
  subst μ₂
  norm_num only [Nat.div_div_eq_div_mul] at hq9'
  (focus
    (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
    first | refine Ends.callToThen (call (t/9) 3 hq9 (by omega) _ (by omega)) ?_ ?_ ?_ ?_ | refine Ends.callToThen (call (t/9) 3 hq9 (by omega)) ?_ ?_ ?_ ?_
    on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hq9'] <;> first | omega | (ring_nf; omega)) | omega | (simp [hq9'] <;> first | omega | (ring_nf; omega)))
    on_goal -1 => omega
    on_goal -1 => (focus
                    try have := Std.space_le (by assumption)
                    try have := Std.const_le (by assumption)
                    simp [Limits.Addr, abs_le, -abs_mul, hq9'] <;> omega)
    on_goal -1 => (rintro q27 μ₃ ⟨hq27',hμ₃⟩ <;> try with_unfolding_none refine Ends.skip ?_))
  subst μ₃
  norm_num only [Nat.div_div_eq_div_mul] at hq27'
  (focus
    (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
    first | refine Ends.callToThen (call (t/27) 3 hq27 (by omega) _ (by omega)) ?_ ?_ ?_ ?_ | refine Ends.callToThen (call (t/27) 3 hq27 (by omega)) ?_ ?_ ?_ ?_
    on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hq27'] <;> first | omega | (ring_nf; omega)) | omega | (simp [hq27'] <;> first | omega | (ring_nf; omega)))
    on_goal -1 => omega
    on_goal -1 => (focus
                    try have := Std.space_le (by assumption)
                    try have := Std.const_le (by assumption)
                    simp [Limits.Addr, abs_le, -abs_mul, hq27'] <;> omega)
    on_goal -1 => (rintro q81 μ₄ ⟨hq81',hμ₄⟩ <;> try with_unfolding_none refine Ends.skip ?_))
  subst μ₄
  norm_num only [Nat.div_div_eq_div_mul] at hq81'
  have hq81ZI : q81=(t : ℤ)/81 := by simpa only [Int.natCast_ediv,Nat.cast_ofNat] using hq81'
  (focus
    (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
    first | refine Ends.callToThen (call (t/81) W hq81 (by omega) _ (by omega)) ?_ ?_ ?_ ?_ | refine Ends.callToThen (call (t/81) W hq81 (by omega)) ?_ ?_ ?_ ?_
    on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hq81'] <;> first | omega | (ring_nf; omega)) | omega | (simp [hq81'] <;> first | omega | (ring_nf; omega)))
    on_goal -1 => omega
    on_goal -1 => (focus
                    try have := Std.space_le (by assumption)
                    try have := Std.const_le (by assumption)
                    simp [Limits.Addr, abs_le, -abs_mul, hq81'] <;> omega)
    on_goal -1 => (rintro i μ₅ ⟨hi,hμ₅⟩ <;> try with_unfolding_none refine Ends.skip ?_))
  subst μ₅
  have hiZI : i=(t : ℤ)/81/(W : ℤ) := by
    simpa only [Int.natCast_ediv,Nat.cast_ofNat] using hi
  (focus
    (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
    refine Ends.setToThen (t/81%W : ℕ) ?_ ?_ ?_
    on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hq81',hi,hremW,hremWI,hq81ZI,hiZI] <;> first | omega | (ring_nf; omega)) | omega | (simp [hq81',hi,hremW,hremWI,hq81ZI,hiZI] <;> first | omega | (ring_nf; omega)))
    on_goal -1 => (focus
                    try have := Std.space_le (by assumption)
                    try have := Std.const_le (by assumption)
                    simp [Limits.Addr, abs_le, -abs_mul, hq81',hi,hremW,hremWI,hq81ZI,hiZI] <;> omega)
    try with_unfolding_none refine Ends.skip ?_)
  (focus
    (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
    refine Ends.setToThen (t/27%3 : ℕ) ?_ ?_ ?_
    on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hq27',hq81',hrem81] <;> first | omega | (ring_nf; omega)) | omega | (simp [hq27',hq81',hrem81] <;> first | omega | (ring_nf; omega)))
    on_goal -1 => (focus
                    try have := Std.space_le (by assumption)
                    try have := Std.const_le (by assumption)
                    simp [Limits.Addr, abs_le, -abs_mul, hq27',hq81',hrem81] <;> omega)
    try with_unfolding_none refine Ends.skip ?_)
  (focus
    (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
    refine Ends.setToThen (t/9%3 : ℕ) ?_ ?_ ?_
    on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hq9',hq27',hrem27] <;> first | omega | (ring_nf; omega)) | omega | (simp [hq9',hq27',hrem27] <;> first | omega | (ring_nf; omega)))
    on_goal -1 => (focus
                    try have := Std.space_le (by assumption)
                    try have := Std.const_le (by assumption)
                    simp [Limits.Addr, abs_le, -abs_mul, hq9',hq27',hrem27] <;> omega)
    try with_unfolding_none refine Ends.skip ?_)
  (focus
    (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
    refine Ends.setToThen (t/3%3 : ℕ) ?_ ?_ ?_
    on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hq3',hq9',hrem9] <;> first | omega | (ring_nf; omega)) | omega | (simp [hq3',hq9',hrem9] <;> first | omega | (ring_nf; omega)))
    on_goal -1 => (focus
                    try have := Std.space_le (by assumption)
                    try have := Std.const_le (by assumption)
                    simp [Limits.Addr, abs_le, -abs_mul, hq3',hq9',hrem9] <;> omega)
    try with_unfolding_none refine Ends.skip ?_)
  (focus
    (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
    refine Ends.setToThen (t%3 : ℕ) ?_ ?_ ?_
    on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hq3',hrem3] <;> first | omega | (ring_nf; omega)) | omega | (simp [hq3',hrem3] <;> first | omega | (ring_nf; omega)))
    on_goal -1 => (focus
                    try have := Std.space_le (by assumption)
                    try have := Std.const_le (by assumption)
                    simp [Limits.Addr, abs_le, -abs_mul, hq3',hrem3] <;> omega)
    try with_unfolding_none refine Ends.skip ?_)
  (focus
    (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
    refine Ends.storeToThen (free) (t/81/W : ℕ) ?_ ?_ ?_
    on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hi] <;> first | omega | (ring_nf; omega)) | omega | (simp [hi] <;> first | omega | (ring_nf; omega)))
    on_goal -1 => (focus
                    try have := Std.space_le (by assumption)
                    try have := Std.const_le (by assumption)
                    simp [Limits.Addr, abs_le, -abs_mul, hi] <;> omega)
    try with_unfolding_none refine Ends.skip ?_)
  (focus
    (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
    refine Ends.storeToThen (free+1) (t/81%W : ℕ) ?_ ?_ ?_
    on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] <;> first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega)))
    on_goal -1 => (focus
                    try have := Std.space_le (by assumption)
                    try have := Std.const_le (by assumption)
                    simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
    try with_unfolding_none refine Ends.skip ?_)
  (focus
    (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
    refine Ends.storeToThen (free+2) (t/27%3 : ℕ) ?_ ?_ ?_
    on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] <;> first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega)))
    on_goal -1 => (focus
                    try have := Std.space_le (by assumption)
                    try have := Std.const_le (by assumption)
                    simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
    try with_unfolding_none refine Ends.skip ?_)
  (focus
    (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
    refine Ends.storeToThen (free+3) (t/9%3 : ℕ) ?_ ?_ ?_
    on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] <;> first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega)))
    on_goal -1 => (focus
                    try have := Std.space_le (by assumption)
                    try have := Std.const_le (by assumption)
                    simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
    try with_unfolding_none refine Ends.skip ?_)
  (focus
    (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
    refine Ends.storeToThen (free+4) (t/3%3 : ℕ) ?_ ?_ ?_
    on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] <;> first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega)))
    on_goal -1 => (focus
                    try have := Std.space_le (by assumption)
                    try have := Std.const_le (by assumption)
                    simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
    try with_unfolding_none refine Ends.skip ?_)
  (focus
    (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
    refine Ends.storeToThen (free+5) (t%3 : ℕ) ?_ ?_ ?_
    on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] <;> first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega)))
    on_goal -1 => (focus
                    try have := Std.space_le (by assumption)
                    try have := Std.const_le (by assumption)
                    simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
    try with_unfolding_none refine Ends.skip ?_)
  (focus
    (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
    refine Ends.setToThen (free : ℕ) ?_ ?_ ?_
    on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] <;> first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega)))
    on_goal -1 => (focus
                    try have := Std.space_le (by assumption)
                    try have := Std.const_le (by assumption)
                    simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
    try with_unfolding_none refine Ends.skip ?_)
  refine ⟨rfl,?_,by ((try refine SameOn.cell ?_) <;> (intro x hx) <;> first | (((repeat ((with_reducible rename SameOn _ _ _ => h) <;> (try have := h x (by omega)) <;> revert h)) <;> intros <;> try simp only [Function.update_apply, wrote] at *) <;> omega) | (simp [] at hx <;> ((repeat ((with_reducible rename SameOn _ _ _ => h) <;> (try have := h x (by omega)) <;> revert h)) <;> intros <;> try simp only [Function.update_apply, wrote] at *) <;> omega) | (((repeat ((with_reducible rename SameOn _ _ _ => h) <;> (try have := h x (by omega)) <;> revert h)) <;> intros <;> try simp only [Function.update_apply, wrote] at *) <;> fail "The cell x may have changed. Each equation ν' x = ν x above comes from a promise SameOn K ν ν' whose condition holds at x. Look for the promise without an equation: its condition K x does not follow from the hypotheses."))⟩
  intro j hj
  have hj' : j < 6 := by simpa only [data,List.length_cons,List.length_nil] using hj
  interval_cases j <;> simp [data]

def program : Program := [body 1,LightSmallDivide.body]

theorem program_meets (hw : (lim.space : ℤ) ≤ lim.word) (hspace : free+6 ≤ lim.space)
    (hword : ((t+W+10 : ℕ) : ℤ) ≤ lim.word) (hd : d < lim.depth) :
    Meets lim program 0 d [W,t,free] μ (time t)
      (fun result ν => result=(free : ℤ) ∧ Seg ν free (data W t) ∧ SameOutside μ ν free 6) :=
  meets rfl rfl hw hspace hword hd

theorem parameter_meets (ht : t < count W)
    (hw : (lim.space : ℤ) ≤ lim.word) (hspace : free+6 ≤ lim.space)
    (hword : ((t+W+10 : ℕ) : ℤ) ≤ lim.word) (hd : d < lim.depth) :
    Meets lim program 0 d [W,t,free] μ (time t)
      (fun result ν => result=(free : ℤ) ∧ Seg ν free (fields (parameter ht)) ∧ SameOutside μ ν free 6) := by
  simpa only [fields_parameter] using program_meets hw hspace hword hd

end ThreeSum.LightColorParameters
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/


