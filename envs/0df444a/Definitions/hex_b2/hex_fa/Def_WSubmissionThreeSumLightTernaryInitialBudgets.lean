-- Prove2me | Definitions.hex_b2.hex_fa.Def_WSubmissionThreeSumLightTernaryInitialBudgets
-- name    : WSubmissionThreeSumLightTernaryInitialBudgets
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-14T13:29:13.384604+00:00
-- url     : https://prove2.me/theorems/b2fa1cf8-c480-57f4-b684-bcd7f02edb0e
-- title:
--   W module Submission.ThreeSum.LightTernaryInitialBudgets
-- statement:
--   Deterministic integer 3SUM in O(n^1.9202794081847461) word-RAM time: a single word-RAM program decides 3SUM on every instance, and for every kappa its running time is O(n^r) with r = 19202794081847461/10^16 on inputs of polynomial magnitude, for all sufficiently large word sizes. The internal threshold is 1920279408184742288378697551909589122/10^36, strictly below the stated rational. mvp593/math 3sum.
-- source:
--   mvp593/math 3sum/publish (Apache-2.0; Wang Jiong-han weighted cache, c0ldzy17/floration ternary construction, Wharton/Bojnal; benchmark Alman-Vassilevska Williams via Anthropic). Lean v4.33.1 native. Internal exponent 1920279408184742288378697551909589122/10^36; mission specialization at 19202794081847461/10^16 by norm_num.

import Definitions.hex_df.hex_5a.Def_WSubmissionThreeSumLightNatPower
import Definitions.hex_fe.hex_42.Def_WSubmissionThreeSumLightArray
import Definitions.hex_ba.hex_ac.Def_WSubmissionThreeSumApspLangTactics
import Definitions.hex_6a.hex_7b.Def_WSubmissionThreeSumApspLangRegions
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

namespace ThreeSum.LightTernaryInitialBudgets
open Light
set_option maxHeartbeats 4000000
set_option maxRecDepth 10000

def determinantBound (K bDigit : ℕ) : ℕ :=(2*K).factorial*bDigit^(2*K)
def initial (K bDigit n J nO : ℕ) : ℕ :=
  nO*n^(2*K)*(J+2)^(2*K)*(determinantBound K bDigit)^2

def body (K bDigit a b scaleBase : ℕ) : Stmt :=
  .call 0 [v 0,k (2*K)] 5 ;;
  .call 0 [v 1 +' k 2,k (2*K)] 6 ;;
  .set 7 (v 2 *' v 5 *' v 6 *' k ((determinantBound K bDigit)^2)) ;;
  .set 8 (v 0 *' v 0) ;;
  .store (v 3 +' k 41) (k 1) ;;
  .store (v 3 +' k 42) (k 1) ;;
  .store (v 3 +' k 43) (k 1) ;;
  .store (v 3 +' k 44) (v 8) ;;
  .store (v 3 +' k 45) (v 8) ;;
  .store (v 3 +' k 46) (v 7) ;;
  .store (v 4) (k a) ;;
  .store (v 4 +' k 1) (k b) ;;
  .store (v 4 +' k 2) (k scaleBase) ;;
  .set 0 (v 7)

def program (K bDigit a b scaleBase : ℕ) : Program :=
  LightNatPower.program++[body K bDigit a b scaleBase]
def time (K : ℕ) : ℕ :=2*LightNatPower.time (2*K)+1000
def word (K bDigit a b scaleBase n J nO : ℕ) : ℕ :=
  initial K bDigit n J nO+n*n+n+J+2+nO+n^(2*K)+(J+2)^(2*K)+
    (determinantBound K bDigit)^2+a+b+scaleBase+2*K+100

/-- Initial denominators and all three thresholds are genuine program
outputs. The paired threshold uses the actual requester/carry row count. -/
theorem program_meets {lim : Limits} {K bDigit a b scaleBase n J nO seed constants d : ℕ}
    (μ : ℕ → ℤ) (hn : 1≤n) (hbDigit : 1≤bDigit)
    (hw : (lim.space : ℤ)≤lim.word) (hseed : seed+47≤constants)
    (hspace : constants+3≤lim.space)
    (hword : (word K bDigit a b scaleBase n J nO : ℤ)≤lim.word) (hd : d<lim.depth) :
    Meets lim (program K bDigit a b scaleBase) 1 d [n,J,nO,seed,constants] μ (time K)
      (fun r ν => r=(initial K bDigit n J nO : ℤ) ∧
        Seg ν (seed+41) [1,1,1,((n*n : ℕ) : ℤ),((n*n : ℕ) : ℤ),(initial K bDigit n J nO : ℤ)] ∧
        Seg ν constants [(a : ℤ),b,scaleBase] ∧
        ∀ x, (x<seed+41 ∨ seed+47≤x) → (x<constants ∨ constants+3≤x) → ν x=μ x) := by
  have hbudget (v : ℕ) (hv : v≤word K bDigit a b scaleBase n J nO) : (v : ℤ)≤lim.word :=
    (Int.ofNat_le.mpr hv).trans hword
  have hDpos : 1≤determinantBound K bDigit := by
    have hp := Nat.mul_pos (Nat.factorial_pos (2*K)) (pow_pos (by omega : 0<bDigit) (2*K))
    exact hp
  have hDsq : 1≤(determinantBound K bDigit)^2 := Nat.one_le_pow _ _ hDpos
  have hLpow : 1≤(J+2)^(2*K) := Nat.one_le_pow _ _ (by omega)
  have hnPow : ((n^(2*K) : ℕ) : ℤ)≤lim.word := hbudget _ (by unfold word; omega)
  have hLPow : (((J+2)^(2*K) : ℕ) : ℤ)≤lim.word := hbudget _ (by unfold word; omega)
  have hJWord : ((J+2 : ℕ) : ℤ)≤lim.word := hbudget _ (by unfold word; omega)
  have heWord : ((2*K : ℕ) : ℤ)≤lim.word := hbudget _ (by unfold word; omega)
  have hnSq : ((n*n : ℕ) : ℤ)≤lim.word := hbudget _ (by unfold word; omega)
  have hinitWord : (initial K bDigit n J nO : ℤ)≤lim.word := hbudget _ (by unfold word; omega)
  have hDword : (((determinantBound K bDigit)^2 : ℕ) : ℤ)≤lim.word := hbudget _ (by unfold word; omega)
  have hNPow := LightNatPower.program_meets (d := d+1) μ heWord
    (fun i hi => (Int.ofNat_le.mpr (Nat.pow_le_pow_right hn hi)).trans hnPow)
  have h0 := hNPow.append [body K bDigit a b scaleBase]
  apply Meets.of_body (by rfl)
  unfold body time
  (focus
    (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
    first | refine Ends.callToThen (h0 _ (by omega)) ?_ ?_ ?_ ?_ | refine Ends.callToThen (h0) ?_ ?_ ?_ ?_
    on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] <;> first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega)))
    on_goal -1 => omega
    on_goal -1 => (focus
                    try have := Std.space_le (by assumption)
                    try have := Std.const_le (by assumption)
                    simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
    on_goal -1 => (rintro rn μn ⟨hrn,hμn⟩ <;> try with_unfolding_none refine Ends.skip ?_))
  subst μn
  have hLPowCall := (LightNatPower.program_meets (d := d+1) μ heWord
    (fun i hi => (Int.ofNat_le.mpr (Nat.pow_le_pow_right (by omega : 1≤J+2) hi)).trans hLPow)).append
      [body K bDigit a b scaleBase]
  (focus
    (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
    first | refine Ends.callToThen (hLPowCall _ (by omega)) ?_ ?_ ?_ ?_ | refine Ends.callToThen (hLPowCall) ?_ ?_ ?_ ?_
    on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] <;> first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega)))
    on_goal -1 => omega
    on_goal -1 => (focus
                    try have := Std.space_le (by assumption)
                    try have := Std.const_le (by assumption)
                    simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
    on_goal -1 => (rintro rl μl ⟨hrl,hμl⟩ <;> try with_unfolding_none refine Ends.skip ?_))
  subst μl
  have hpart2 : nO*n^(2*K)*(J+2)^(2*K)≤initial K bDigit n J nO :=
    Nat.le_mul_of_pos_right _ (by omega)
  have hpart1 : nO*n^(2*K)≤initial K bDigit n J nO :=
    (Nat.le_mul_of_pos_right _ (by omega : 0<(J+2)^(2*K))).trans hpart2
  have hpart1Z : (nO : ℤ)*(n : ℤ)^(2*K)≤lim.word := by exact_mod_cast (Int.ofNat_le.mpr hpart1).trans hinitWord
  have hpart2Z : (nO : ℤ)*(n : ℤ)^(2*K)*((J : ℤ)+2)^(2*K)≤lim.word := by exact_mod_cast (Int.ofNat_le.mpr hpart2).trans hinitWord
  have hpart3Z : (nO : ℤ)*(n : ℤ)^(2*K)*((J : ℤ)+2)^(2*K)*
      (((determinantBound K bDigit)^2 : ℕ) : ℤ)≤lim.word := by exact_mod_cast hinitWord
  have hpart1N : 0≤(nO : ℤ)*(n : ℤ)^(2*K) := by positivity
  have hpart2N : 0≤(nO : ℤ)*(n : ℤ)^(2*K)*((J : ℤ)+2)^(2*K) := by positivity
  have hpart3N : 0≤(nO : ℤ)*(n : ℤ)^(2*K)*((J : ℤ)+2)^(2*K)*
      (((determinantBound K bDigit)^2 : ℕ) : ℤ) := by positivity
  have hDwordFull : (determinantBound K bDigit : ℤ)^2≤lim.word := by exact_mod_cast hDword
  have hpart3Full : (nO : ℤ)*(n : ℤ)^(2*K)*((J : ℤ)+2)^(2*K)*
      (determinantBound K bDigit : ℤ)^2≤lim.word := by exact_mod_cast hinitWord
  have hpart3FullN : 0≤(nO : ℤ)*(n : ℤ)^(2*K)*((J : ℤ)+2)^(2*K)*
      (determinantBound K bDigit : ℤ)^2 := by positivity
  (focus
    (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
    refine Ends.setToThen (initial K bDigit n J nO : ℕ) ?_ ?_ ?_
    on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, initial,hrn,hrl] <;> first | omega | (ring_nf; omega)) | omega | (simp [initial,hrn,hrl] <;> first | omega | (ring_nf; omega)))
    on_goal -1 => (focus
                    try have := Std.space_le (by assumption)
                    try have := Std.const_le (by assumption)
                    simp [Limits.Addr, abs_le, -abs_mul, initial,hrn,hrl] <;> omega)
    try with_unfolding_none refine Ends.skip ?_)
  have hnSqN : 0≤(n : ℤ)*(n : ℤ) := by positivity
  (focus
    (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
    refine Ends.setToThen (n*n : ℕ) ?_ ?_ ?_
    on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] <;> first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega)))
    on_goal -1 => (focus
                    try have := Std.space_le (by assumption)
                    try have := Std.const_le (by assumption)
                    simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
    try with_unfolding_none refine Ends.skip ?_)
  (focus
    (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
    refine Ends.storeToThen (seed+41) (1 : ℕ) ?_ ?_ ?_
    on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] <;> first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega)))
    on_goal -1 => (focus
                    try have := Std.space_le (by assumption)
                    try have := Std.const_le (by assumption)
                    simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
    try with_unfolding_none refine Ends.skip ?_)
  (focus
    (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
    refine Ends.storeToThen (seed+42) (1 : ℕ) ?_ ?_ ?_
    on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] <;> first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega)))
    on_goal -1 => (focus
                    try have := Std.space_le (by assumption)
                    try have := Std.const_le (by assumption)
                    simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
    try with_unfolding_none refine Ends.skip ?_)
  (focus
    (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
    refine Ends.storeToThen (seed+43) (1 : ℕ) ?_ ?_ ?_
    on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] <;> first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega)))
    on_goal -1 => (focus
                    try have := Std.space_le (by assumption)
                    try have := Std.const_le (by assumption)
                    simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
    try with_unfolding_none refine Ends.skip ?_)
  (focus
    (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
    refine Ends.storeToThen (seed+44) (n*n : ℕ) ?_ ?_ ?_
    on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] <;> first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega)))
    on_goal -1 => (focus
                    try have := Std.space_le (by assumption)
                    try have := Std.const_le (by assumption)
                    simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
    try with_unfolding_none refine Ends.skip ?_)
  (focus
    (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
    refine Ends.storeToThen (seed+45) (n*n : ℕ) ?_ ?_ ?_
    on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] <;> first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega)))
    on_goal -1 => (focus
                    try have := Std.space_le (by assumption)
                    try have := Std.const_le (by assumption)
                    simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
    try with_unfolding_none refine Ends.skip ?_)
  (focus
    (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
    refine Ends.storeToThen (seed+46) (initial K bDigit n J nO : ℕ) ?_ ?_ ?_
    on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] <;> first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega)))
    on_goal -1 => (focus
                    try have := Std.space_le (by assumption)
                    try have := Std.const_le (by assumption)
                    simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
    try with_unfolding_none refine Ends.skip ?_)
  have haWord := hbudget a (by unfold word; omega)
  have hbWord := hbudget b (by unfold word; omega)
  have hsWord := hbudget scaleBase (by unfold word; omega)
  (focus
    (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
    refine Ends.storeToThen (constants) (a : ℕ) ?_ ?_ ?_
    on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] <;> first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega)))
    on_goal -1 => (focus
                    try have := Std.space_le (by assumption)
                    try have := Std.const_le (by assumption)
                    simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
    try with_unfolding_none refine Ends.skip ?_)
  (focus
    (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
    refine Ends.storeToThen (constants+1) (b : ℕ) ?_ ?_ ?_
    on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] <;> first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega)))
    on_goal -1 => (focus
                    try have := Std.space_le (by assumption)
                    try have := Std.const_le (by assumption)
                    simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
    try with_unfolding_none refine Ends.skip ?_)
  (focus
    (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
    refine Ends.storeToThen (constants+2) (scaleBase : ℕ) ?_ ?_ ?_
    on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] <;> first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega)))
    on_goal -1 => (focus
                    try have := Std.space_le (by assumption)
                    try have := Std.const_le (by assumption)
                    simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
    try with_unfolding_none refine Ends.skip ?_)
  (focus
    (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
    refine Ends.setToThen (initial K bDigit n J nO : ℕ) ?_ ?_ ?_
    on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] <;> first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega)))
    on_goal -1 => (focus
                    try have := Std.space_le (by assumption)
                    try have := Std.const_le (by assumption)
                    simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
    try with_unfolding_none refine Ends.skip ?_)
  refine ⟨by simp,?_,?_,?_⟩
  · simp [seg_cons,Function.update_apply]
    omega
  · simp [seg_cons,Function.update_apply]
  · intro x hx hy
    dsimp only [State.mem]
    repeat rw [Function.update_of_ne (by omega)]

end ThreeSum.LightTernaryInitialBudgets
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/


