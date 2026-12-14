-- Prove2me | Definitions.hex_4a.hex_3a.Def_WSubmissionWeightedGlobalLightExtensionBackendSetup
-- name    : WSubmissionWeightedGlobalLightExtensionBackendSetup
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-14T15:27:16.005227+00:00
-- url     : https://prove2.me/theorems/4a3ab1e5-1b37-54b6-915d-aaaf02e72111
-- title:
--   W module Submission.Weighted.Global.LightExtensionBackendSetup
-- statement:
--   Deterministic integer 3SUM in O(n^1.9202794081847461) word-RAM time: a single word-RAM program decides 3SUM on every instance, and for every kappa its running time is O(n^r) with r = 19202794081847461/10^16 on inputs of polynomial magnitude, for all sufficiently large word sizes. The internal threshold is 1920279408184742288378697551909589122/10^36, strictly below the stated rational. mvp593/math 3sum.
-- source:
--   mvp593/math 3sum/publish (Apache-2.0; Wang Jiong-han weighted cache, c0ldzy17/floration ternary construction, Wharton/Bojnal; benchmark Alman-Vassilevska Williams via Anthropic). Lean v4.33.1 native. Internal exponent 1920279408184742288378697551909589122/10^36; mission specialization at 19202794081847461/10^16 by norm_num.

import Definitions.hex_1e.hex_ae.Def_WSubmissionWeightedGlobalBank
import Definitions.hex_da.hex_da.Def_WSubmissionThreeSumLightExtensionBackendLayout
import Definitions.hex_e5.hex_c1.Def_WSubmissionThreeSumApspLangLibCopy
import Definitions.hex_8d.hex_b2.Def_WSubmissionThreeSumApspLangLibSeg
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
/-
Adapted from proof-factory/3sum-bound, commit
8af82141280754b0c46d3dacb926426265da6f99. Apache-2.0.
Global caller migration for weighted caches and the new rational type.
This source is a proof obligation until it has passed Lean checking.
-/

noncomputable section
namespace ThreeSum.LightWeightedGlobalExtensionBackendSetup
open Light TernaryExtensionEncoding LightExtensionBackendLayout
set_option maxHeartbeats 6000000
set_option maxRecDepth 10000

/-- p,dimension,q,J,base; every physical address is computed by real instructions. -/
def body : Stmt :=
  .set 5 (k 2 *' v 1) ;;
  .set 6 (v 4 +' v 5 +' k 1) ;;
  .set 7 (v 6 +' v 5) ;;
  .set 8 (v 7 +' k 10) ;;
  .set 9 (v 2 *' v 2) ;;
  .set 10 (v 3 +' k 2) ;;
  .set 11 (v 9 *' v 10) ;;
  .set 12 (v 8 +' v 9) ;;
  .set 13 (v 12 +' v 11) ;;
  .set 14 (v 13 +' v 11) ;;
  .set 15 (v 14 +' v 1) ;;
  .set 16 (v 15 +' v 1) ;;
  .set 17 (v 16 +' v 1) ;;
  .set 18 (v 17 +' v 5) ;;
  .set 19 (v 18 +' v 5) ;;
  .set 20 (v 14 +' v 5) ;;
  .call 37 [v 0,v 1,v 2,v 4,v 6,v 7,v 14,v 20,v 7,v 8,v 12,v 13,
    v 14,v 15,v 16,v 17,v 18,v 19,v 3] 0

def program : Program := LightExtensionBackend.program++[body]

def time (base d p q J : ℕ) : ℕ :=
  LightExtensionBackend.time (factor base d p q J) q J (a base d q J) (b base d q J)
    (h base d q J) (r base d q J) (prod base d q J) (sum base d q J)
    (LightIrreducibleFinder.uniformFactorTime d p q)+500

instance factorPrime (base d p q J : ℕ) [Fact p.Prime] : Fact (factor base d p q J).p.Prime := by
  simpa only [factor] using (inferInstance : Fact p.Prime)

variable {lim : Limits} {depth : ℕ}

theorem program_meets {base d p q J : ℕ} [Fact p.Prime]
    (μ : ℕ → ℤ) (hdim : 0 < d) (hq : p^d=q)
    (hw : (lim.space : ℤ) ≤ lim.word) (hd : depth+14 < lim.depth)
    (hspace : base+reserve d p q J ≤ lim.space) :
    Meets lim program 38 depth [p,d,q,J,base] μ (time base d p q J)
      (fun z ν => ∃ c < q, z=(c+1 : ℕ) ∧ Irreducible (monicOfCode (p := p) d c) ∧
        (∀ s < q*q, ∀ i < J+2, ν (physical base d q J+s*(J+2)+i)=
          (LightExtensionSeedMatrix.value
            (encodedMul (LightExtensionBackend.modulusMonic (factor base d p q J) c)) q p s
            (TernarySignedLayout.offset J i) : ℤ)) ∧ Kept μ ν base) := by
  have hp : 1 < p := (Fact.out : p.Prime).one_lt
  have hqpos : 0 < q := by rw [←hq]; positivity
  let finish := sum base d q J+2*d
  have hEnd : finish ≤ lim.space := (end_le base d p q J).trans hspace
  have hfinishWord : (finish : ℤ) ≤ lim.word := (Int.ofNat_le.mpr hEnd).trans hw
  have hQ : q*q ≤ q*q*(J+2) := Nat.le_mul_of_pos_right _ (by omega)
  have hLen : J+2 ≤ q*q*(J+2) := Nat.le_mul_of_pos_left _ (by nlinarith)
  have hqQQ : q ≤ q*q := by nlinarith
  have hb (n : ℕ) (hn : n ≤ finish) : (n : ℤ) ≤ lim.word :=
    (Int.ofNat_le.mpr hn).trans hfinishWord
  have hdWord := hb d (by dsimp [finish,sum,prod,r,h,b,a,physical,logical,table,ctx,target]; omega)
  have h2dWord := hb (2*d) (by dsimp [finish,sum,prod,r,h,b,a,physical,logical,table,ctx,target]; omega)
  have hbaseWord := hb base (by dsimp [finish,sum,prod,r,h,b,a,physical,logical,table,ctx,target]; omega)
  have htargetWord := hb (target base d) (by dsimp [finish,sum,prod,r,h,b,a,physical,logical,table,ctx]; omega)
  have hctxWord := hb (ctx base d) (by dsimp [finish,sum,prod,r,h,b,a,physical,logical,table]; omega)
  have htableWord := hb (table base d) (by dsimp [finish,sum,prod,r,h,b,a,physical,logical]; omega)
  have hQQWord := hb (q*q) (by dsimp [finish,sum,prod,r,h,b,a,physical,logical,table,ctx,target]; omega)
  have hLenWord := hb (J+2) (by dsimp [finish,sum,prod,r,h,b,a,physical,logical,table,ctx,target]; omega)
  have hProdWord := hb (q*q*(J+2)) (by dsimp [finish,sum,prod,r,h,b,a,physical,logical,table,ctx,target]; omega)
  have hlogicalWord := hb (logical base d q) (by dsimp [finish,sum,prod,r,h,b,a,physical]; omega)
  have hphysicalWord := hb (physical base d q J) (by dsimp [finish,sum,prod,r,h,b,a]; omega)
  have haWord := hb (a base d q J) (by dsimp [finish,sum,prod,r,h,b]; omega)
  have hbWord := hb (b base d q J) (by dsimp [finish,sum,prod,r,h]; omega)
  have hhWord := hb (h base d q J) (by dsimp [finish,sum,prod,r]; omega)
  have hrWord := hb (r base d q J) (by dsimp [finish,sum,prod]; omega)
  have hprodWord := hb (prod base d q J) (by dsimp [finish,sum]; omega)
  have hsumWord := hb (sum base d q J) (by dsimp [finish]; omega)
  have hrightWord := hb (a base d q J+2*d) (by dsimp [finish,sum,prod,r,h,b]; omega)
  have hQQInt : (q : ℤ)*(q : ℤ) ≤ lim.word := by exact_mod_cast hQQWord
  have hQQNonneg : 0 ≤ (q : ℤ)*(q : ℤ) := by positivity
  have hProdInt : (q : ℤ)*(q : ℤ)*((J : ℤ)+2) ≤ lim.word := by exact_mod_cast hProdWord
  have hProdNonneg : 0 ≤ (q : ℤ)*(q : ℤ)*((J : ℤ)+2) := by positivity
  have targetCalc : (base : ℤ)+2*(d : ℤ)+1 ≤ lim.word := by
    simpa only [target,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one] using htargetWord
  have ctxCalc : (target base d : ℤ)+2*(d : ℤ) ≤ lim.word := by
    simpa only [ctx,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] using hctxWord
  have tableCalc : (ctx base d : ℤ)+10 ≤ lim.word := by
    simpa only [table,Nat.cast_add,Nat.cast_ofNat] using htableWord
  have logicalCalc : (table base d : ℤ)+(q : ℤ)*(q : ℤ) ≤ lim.word := by
    simpa only [logical,Nat.cast_add,Nat.cast_mul] using hlogicalWord
  have physicalCalc : (logical base d q : ℤ)+(q : ℤ)*(q : ℤ)*((J : ℤ)+2) ≤ lim.word := by
    simpa only [physical,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] using hphysicalWord
  have aCalc : (physical base d q J : ℤ)+(q : ℤ)*(q : ℤ)*((J : ℤ)+2) ≤ lim.word := by
    simpa only [a,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] using haWord
  have bCalc : (a base d q J : ℤ)+(d : ℤ) ≤ lim.word := by
    simpa only [b,Nat.cast_add] using hbWord
  have hCalc : (b base d q J : ℤ)+(d : ℤ) ≤ lim.word := by
    simpa only [h,Nat.cast_add] using hhWord
  have rCalc : (h base d q J : ℤ)+(d : ℤ) ≤ lim.word := by
    simpa only [r,Nat.cast_add] using hrWord
  have prodCalc : (r base d q J : ℤ)+2*(d : ℤ) ≤ lim.word := by
    simpa only [prod,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] using hprodWord
  have sumCalc : (prod base d q J : ℤ)+2*(d : ℤ) ≤ lim.word := by
    simpa only [sum,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] using hsumWord
  have hbudget := budget base d p q J hp hdim hq hw hspace
  have hc := (LightExtensionBackend.program_meets (factor base d p q J) (depth := depth+1)
    μ hw (by omega) hbudget hq.symm).append [body]
  apply Meets.of_body (show program[38]?=some body from rfl)
  unfold body time
  (focus
    (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
    refine Ends.setToThen (2*d : ℕ) ?_ ?_ ?_
    on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] <;> first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega)))
    on_goal -1 => (focus
                    try have := Std.space_le (by assumption)
                    try have := Std.const_le (by assumption)
                    simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
    try with_unfolding_none refine Ends.skip ?_)
  (focus
    (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
    refine Ends.setToThen (target base d) ?_ ?_ ?_
    on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, target] <;> first | omega | (ring_nf; omega)) | omega | (simp [target] <;> first | omega | (ring_nf; omega)))
    on_goal -1 => (focus
                    try have := Std.space_le (by assumption)
                    try have := Std.const_le (by assumption)
                    simp [Limits.Addr, abs_le, -abs_mul, target] <;> omega)
    try with_unfolding_none refine Ends.skip ?_)
  (focus
    (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
    refine Ends.setToThen (ctx base d) ?_ ?_ ?_
    on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, ctx] <;> first | omega | (ring_nf; omega)) | omega | (simp [ctx] <;> first | omega | (ring_nf; omega)))
    on_goal -1 => (focus
                    try have := Std.space_le (by assumption)
                    try have := Std.const_le (by assumption)
                    simp [Limits.Addr, abs_le, -abs_mul, ctx] <;> omega)
    try with_unfolding_none refine Ends.skip ?_)
  (focus
    (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
    refine Ends.setToThen (table base d) ?_ ?_ ?_
    on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, table] <;> first | omega | (ring_nf; omega)) | omega | (simp [table] <;> first | omega | (ring_nf; omega)))
    on_goal -1 => (focus
                    try have := Std.space_le (by assumption)
                    try have := Std.const_le (by assumption)
                    simp [Limits.Addr, abs_le, -abs_mul, table] <;> omega)
    try with_unfolding_none refine Ends.skip ?_)
  (focus
    (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
    refine Ends.setToThen (q*q : ℕ) ?_ ?_ ?_
    on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] <;> first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega)))
    on_goal -1 => (focus
                    try have := Std.space_le (by assumption)
                    try have := Std.const_le (by assumption)
                    simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
    try with_unfolding_none refine Ends.skip ?_)
  (focus
    (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
    refine Ends.setToThen (J+2 : ℕ) ?_ ?_ ?_
    on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] <;> first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega)))
    on_goal -1 => (focus
                    try have := Std.space_le (by assumption)
                    try have := Std.const_le (by assumption)
                    simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
    try with_unfolding_none refine Ends.skip ?_)
  (focus
    (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
    refine Ends.setToThen (q*q*(J+2) : ℕ) ?_ ?_ ?_
    on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] <;> first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega)))
    on_goal -1 => (focus
                    try have := Std.space_le (by assumption)
                    try have := Std.const_le (by assumption)
                    simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
    try with_unfolding_none refine Ends.skip ?_)
  (focus
    (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
    refine Ends.setToThen (logical base d q) ?_ ?_ ?_
    on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, logical] <;> first | omega | (ring_nf; omega)) | omega | (simp [logical] <;> first | omega | (ring_nf; omega)))
    on_goal -1 => (focus
                    try have := Std.space_le (by assumption)
                    try have := Std.const_le (by assumption)
                    simp [Limits.Addr, abs_le, -abs_mul, logical] <;> omega)
    try with_unfolding_none refine Ends.skip ?_)
  (focus
    (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
    refine Ends.setToThen (physical base d q J) ?_ ?_ ?_
    on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, physical] <;> first | omega | (ring_nf; omega)) | omega | (simp [physical] <;> first | omega | (ring_nf; omega)))
    on_goal -1 => (focus
                    try have := Std.space_le (by assumption)
                    try have := Std.const_le (by assumption)
                    simp [Limits.Addr, abs_le, -abs_mul, physical] <;> omega)
    try with_unfolding_none refine Ends.skip ?_)
  (focus
    (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
    refine Ends.setToThen (a base d q J) ?_ ?_ ?_
    on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, a] <;> first | omega | (ring_nf; omega)) | omega | (simp [a] <;> first | omega | (ring_nf; omega)))
    on_goal -1 => (focus
                    try have := Std.space_le (by assumption)
                    try have := Std.const_le (by assumption)
                    simp [Limits.Addr, abs_le, -abs_mul, a] <;> omega)
    try with_unfolding_none refine Ends.skip ?_)
  (focus
    (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
    refine Ends.setToThen (b base d q J) ?_ ?_ ?_
    on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, b] <;> first | omega | (ring_nf; omega)) | omega | (simp [b] <;> first | omega | (ring_nf; omega)))
    on_goal -1 => (focus
                    try have := Std.space_le (by assumption)
                    try have := Std.const_le (by assumption)
                    simp [Limits.Addr, abs_le, -abs_mul, b] <;> omega)
    try with_unfolding_none refine Ends.skip ?_)
  (focus
    (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
    refine Ends.setToThen (h base d q J) ?_ ?_ ?_
    on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h] <;> first | omega | (ring_nf; omega)) | omega | (simp [h] <;> first | omega | (ring_nf; omega)))
    on_goal -1 => (focus
                    try have := Std.space_le (by assumption)
                    try have := Std.const_le (by assumption)
                    simp [Limits.Addr, abs_le, -abs_mul, h] <;> omega)
    try with_unfolding_none refine Ends.skip ?_)
  (focus
    (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
    refine Ends.setToThen (r base d q J) ?_ ?_ ?_
    on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, r] <;> first | omega | (ring_nf; omega)) | omega | (simp [r] <;> first | omega | (ring_nf; omega)))
    on_goal -1 => (focus
                    try have := Std.space_le (by assumption)
                    try have := Std.const_le (by assumption)
                    simp [Limits.Addr, abs_le, -abs_mul, r] <;> omega)
    try with_unfolding_none refine Ends.skip ?_)
  (focus
    (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
    refine Ends.setToThen (prod base d q J) ?_ ?_ ?_
    on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, prod] <;> first | omega | (ring_nf; omega)) | omega | (simp [prod] <;> first | omega | (ring_nf; omega)))
    on_goal -1 => (focus
                    try have := Std.space_le (by assumption)
                    try have := Std.const_le (by assumption)
                    simp [Limits.Addr, abs_le, -abs_mul, prod] <;> omega)
    try with_unfolding_none refine Ends.skip ?_)
  (focus
    (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
    refine Ends.setToThen (sum base d q J) ?_ ?_ ?_
    on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, sum] <;> first | omega | (ring_nf; omega)) | omega | (simp [sum] <;> first | omega | (ring_nf; omega)))
    on_goal -1 => (focus
                    try have := Std.space_le (by assumption)
                    try have := Std.const_le (by assumption)
                    simp [Limits.Addr, abs_le, -abs_mul, sum] <;> omega)
    try with_unfolding_none refine Ends.skip ?_)
  (focus
    (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
    refine Ends.setToThen (a base d q J+2*d : ℕ) ?_ ?_ ?_
    on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] <;> first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega)))
    on_goal -1 => (focus
                    try have := Std.space_le (by assumption)
                    try have := Std.const_le (by assumption)
                    simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
    try with_unfolding_none refine Ends.skip ?_)
  (focus
    (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
    first | refine Ends.callToThen (hc _ (by omega)) ?_ ?_ ?_ ?_ | refine Ends.callToThen (hc) ?_ ?_ ?_ ?_
    on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, args,factor] <;> first | omega | (ring_nf; omega)) | omega | (simp [args,factor] <;> first | omega | (ring_nf; omega)))
    on_goal -1 => omega
    on_goal -1 => (focus
                    try have := Std.space_le (by assumption)
                    try have := Std.const_le (by assumption)
                    simp [Limits.Addr, abs_le, -abs_mul, args,factor] <;> omega)
    on_goal -1 => (rintro z ν hz <;> try with_unfolding_none refine Ends.skip ?_))
  exact hz

end ThreeSum.LightWeightedGlobalExtensionBackendSetup
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/


