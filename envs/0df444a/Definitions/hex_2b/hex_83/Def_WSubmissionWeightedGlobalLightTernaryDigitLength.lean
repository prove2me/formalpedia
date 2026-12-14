-- Prove2me | Definitions.hex_2b.hex_83.Def_WSubmissionWeightedGlobalLightTernaryDigitLength
-- name    : WSubmissionWeightedGlobalLightTernaryDigitLength
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-14T13:29:55.735669+00:00
-- url     : https://prove2.me/theorems/2b836e65-80ef-55b5-a705-e70d5b0e381b
-- title:
--   W module Submission.Weighted.Global.LightTernaryDigitLength
-- statement:
--   Deterministic integer 3SUM in O(n^1.9202794081847461) word-RAM time: a single word-RAM program decides 3SUM on every instance, and for every kappa its running time is O(n^r) with r = 19202794081847461/10^16 on inputs of polynomial magnitude, for all sufficiently large word sizes. The internal threshold is 1920279408184742288378697551909589122/10^36, strictly below the stated rational. mvp593/math 3sum.
-- source:
--   mvp593/math 3sum/publish (Apache-2.0; Wang Jiong-han weighted cache, c0ldzy17/floration ternary construction, Wharton/Bojnal; benchmark Alman-Vassilevska Williams via Anthropic). Lean v4.33.1 native. Internal exponent 1920279408184742288378697551909589122/10^36; mission specialization at 19202794081847461/10^16 by norm_num.

import Definitions.hex_1e.hex_ae.Def_WSubmissionWeightedGlobalBank
import Definitions.hex_f4.hex_a6.Def_WSubmissionWeightedGlobalTernarySignedPadding
import Definitions.hex_aa.hex_4a.Def_WSubmissionThreeSumApspLangLibLogs
import Definitions.hex_ba.hex_ac.Def_WSubmissionThreeSumApspLangTactics
import Definitions.hex_6a.hex_7b.Def_WSubmissionThreeSumApspLangRegions
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
/-
Adapted from proof-factory/3sum-bound, commit
8af82141280754b0c46d3dacb926426265da6f99. Apache-2.0.
Global caller migration for weighted caches and the new rational type.
This source is a proof obligation until it has passed Lean checking.
-/

/-! Executed arbitrary fixed-base digit length and exact zero-padding. -/
namespace ThreeSum.LightWeightedGlobalDigitLength
open Light WeightedGlobalSignedPadding

def clogBody : Stmt :=
  .set 2 (k 0) ;;
  .set 3 (k 1) ;;
  .while (v 3 <' v 0) (
    .set 3 (v 3 *' v 1) ;;
    .set 2 (v 2 +' k 1)) ;;
  .set 0 (v 2)

def clogTime (b x : ℕ) : ℕ := 20*Nat.clog b x+20
def word (b x : ℕ) : ℕ := b*x+b+x+8

variable {lim : Limits} {P : Program} {d : ℕ}

theorem clog_meets {p b x : ℕ} (hp : P[p]?=some clogBody) (μ : ℕ→ℤ)
    (hb : 1<b) (hx : 0<x) (hword : (word b x : ℤ)≤lim.word) :
    Meets lim P p d [x,b] μ (clogTime b x)
      (fun r ν => r=(Nat.clog b x : ℤ) ∧ ν=μ) := by
  have hfit (z : ℕ) (hz : z≤word b x) : (z : ℤ)≤lim.word :=
    (Int.ofNat_le.mpr hz).trans hword
  have hX := hfit x (by unfold word; omega)
  have hB := hfit b (by unfold word; omega)
  have h1 := hfit 1 (by unfold word; omega)
  have hcap := clog_power_bound hb hx
  have hle := Nat.le_pow_clog hb x
  have hcount : Nat.clog b x≤x := Nat.clog_le_of_le_pow (Nat.lt_pow_self hb).le
  have hCount := hfit (Nat.clog b x) (by unfold word; omega)
  apply Meets.of_body hp
  unfold clogBody clogTime
  (focus
    (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
    refine Ends.setToThen (0 : ℕ) ?_ ?_ ?_
    on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] <;> first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega)))
    on_goal -1 => (focus
                    try have := Std.space_le (by assumption)
                    try have := Std.const_le (by assumption)
                    simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
    try with_unfolding_none refine Ends.skip ?_)
  (focus
    (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
    refine Ends.setToThen (1 : ℕ) ?_ ?_ ?_
    on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] <;> first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega)))
    on_goal -1 => (focus
                    try have := Std.space_le (by assumption)
                    try have := Std.const_le (by assumption)
                    simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
    try with_unfolding_none refine Ends.skip ?_)
  refine Ends.next (12*Nat.clog b x+4) (Ends.whileBlock
    (fun i σ => σ=⟨frame [x,b,i,(b^i : ℕ)],μ⟩) (Nat.clog b x)
    (by simp) ?round ?done (by (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] <;> first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega)))))
  case round =>
    rintro i _ hi rfl
    have hlt : b^i<x := (Nat.lt_clog_iff_pow_lt hb).mp hi
    have hiX : i<x := lt_trans (Nat.lt_pow_self hb) hlt
    have hprod : b^i*b≤word b x := by
      have hm := Nat.mul_le_mul_right b hlt.le
      unfold word
      nlinarith
    have hprodW : ((b^i : ℕ) : ℤ)*(b : ℤ)≤lim.word := by
      exact_mod_cast hfit (b^i*b) hprod
    have hprod0 : (0 : ℤ)≤((b^i : ℕ) : ℤ)*(b : ℤ) := by positivity
    rw [pow_succ]
    generalize b^i=q at hlt hprodW hprod0 ⊢
    exact ⟨by (focus
                try have := Std.space_le (by assumption)
                try have := Std.const_le (by assumption)
                simp [Limits.Addr, abs_le, -abs_mul] <;> omega),by (focus
                              try have := Std.space_le (by assumption)
                              try have := Std.const_le (by assumption)
                              simp [Limits.Addr, abs_le, -abs_mul] <;> omega),by (focus
                                            try have := Std.space_le (by assumption)
                                            try have := Std.const_le (by assumption)
                                            simp [Limits.Addr, abs_le, -abs_mul] <;> omega),by simp [update_frame_setLocal]⟩
  case done =>
    rintro _ rfl
    have hpower := hfit (b^Nat.clog b x) (by unfold word; omega)
    generalize b^Nat.clog b x=q at hle hpower ⊢
    refine ⟨by (focus
                 try have := Std.space_le (by assumption)
                 try have := Std.const_le (by assumption)
                 simp [Limits.Addr, abs_le, -abs_mul] <;> omega),by (focus
                               try have := Std.space_le (by assumption)
                               try have := Std.const_le (by assumption)
                               simp [Limits.Addr, abs_le, -abs_mul] <;> omega),?_⟩
    (focus
      (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
      refine Ends.setToThen (Nat.clog b x : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] <;> first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => (focus
                      try have := Std.space_le (by assumption)
                      try have := Std.const_le (by assumption)
                      simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
    exact ⟨rfl,rfl⟩

def body (pClog : ℕ) : Stmt :=
  .set 3 (k 4 *' v 0 +' k 1) ;;
  .call pClog [v 3,v 1] 4 ;;
  .set 0 (v 4 +' v 2 +' k 1)

def time (b U : ℕ) : ℕ := clogTime b (4*U+1)+60

theorem meets {pMain pClog b U r : ℕ}
    (hmain : P[pMain]?=some (body pClog)) (hclog : P[pClog]?=some clogBody)
    (μ : ℕ→ℤ) (hb : 1<b) (hd : d<lim.depth)
    (hword : (word b (4*U+1)+r+4 : ℤ)≤lim.word) :
    Meets lim P pMain d [U,b,r] μ (time b U)
      (fun J ν => J=(paddedLength b U r : ℤ) ∧ ν=μ) := by
  have hW : (word b (4*U+1) : ℤ)≤lim.word := by omega
  have hcount : Nat.clog b (4*U+1)≤4*U+1 := Nat.clog_le_of_le_pow (Nat.lt_pow_self hb).le
  have hdata : ((4*U+1 : ℕ) : ℤ)≤lim.word := by unfold word at hword; omega
  have hU : (U : ℤ)≤lim.word := by omega
  have hprod : (4 : ℤ)*U≤lim.word := by omega
  have hJ : (paddedLength b U r : ℤ)≤lim.word := by
    unfold paddedLength digitLength word at *
    push_cast
    omega
  apply Meets.of_body hmain
  unfold body time
  (focus
    (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
    refine Ends.setToThen (4*U+1 : ℕ) ?_ ?_ ?_
    on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, clogTime] <;> first | omega | (ring_nf; omega)) | omega | (simp [clogTime] <;> first | omega | (ring_nf; omega)))
    on_goal -1 => (focus
                    try have := Std.space_le (by assumption)
                    try have := Std.const_le (by assumption)
                    simp [Limits.Addr, abs_le, -abs_mul, clogTime] <;> omega)
    try with_unfolding_none refine Ends.skip ?_)
  (focus
    (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
    first | refine Ends.callToThen (clog_meets (d := d+1) (b := b) (x := 4*U+1) hclog μ hb (by omega) hW _ (by omega)) ?_ ?_ ?_ ?_ | refine Ends.callToThen (clog_meets (d := d+1) (b := b) (x := 4*U+1) hclog μ hb (by omega) hW) ?_ ?_ ?_ ?_
    on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, clogTime] <;> first | omega | (ring_nf; omega)) | omega | (simp [clogTime] <;> first | omega | (ring_nf; omega)))
    on_goal -1 => omega
    on_goal -1 => (focus
                    try have := Std.space_le (by assumption)
                    try have := Std.const_le (by assumption)
                    simp [Limits.Addr, abs_le, -abs_mul, clogTime] <;> omega)
    on_goal -1 => (rintro J ν ⟨hJval,hmem⟩ <;> try with_unfolding_none refine Ends.skip ?_))
  subst ν
  have hJlim : (Nat.clog b (4*U+1) : ℤ)+(r : ℤ)+1≤lim.word := by
    simpa only [paddedLength,digitLength,Nat.cast_add,Nat.cast_one] using hJ
  have hfit : J+(r : ℤ)+1≤lim.word := by rw [hJval]; exact hJlim
  (focus
    (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
    refine Ends.setToThen (paddedLength b U r : ℕ) ?_ ?_ ?_
    on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hJval,paddedLength,digitLength,clogTime] <;> first | omega | (ring_nf; omega)) | omega | (simp [hJval,paddedLength,digitLength,clogTime] <;> first | omega | (ring_nf; omega)))
    on_goal -1 => (focus
                    try have := Std.space_le (by assumption)
                    try have := Std.const_le (by assumption)
                    simp [Limits.Addr, abs_le, -abs_mul, hJval,paddedLength,digitLength,clogTime] <;> omega)
    try with_unfolding_none refine Ends.skip ?_)
  exact ⟨rfl,rfl⟩

def program : Program := [body 1,clogBody]

theorem program_meets {b U r : ℕ} (μ : ℕ→ℤ) (hb : 1<b) (hd : d<lim.depth)
    (hword : (word b (4*U+1)+r+4 : ℤ)≤lim.word) :
    Meets lim program 0 d [U,b,r] μ (time b U)
      (fun J ν => J=(paddedLength b U r : ℤ) ∧ ν=μ) :=
  meets rfl rfl μ hb hd hword

theorem time_bound {b : ℕ} (hb : 1<b) (U : ℕ) :
    time b U≤20*Nat.log 2 (3*U+1)+120 := by
  have hl := Nat.lt_pow_succ_log_self (by decide : 1<(2 : ℕ)) (3*U+1)
  have hh : 4*U+1≤2^(Nat.log 2 (3*U+1)+2) := by
    rw [show Nat.log 2 (3*U+1)+2=(Nat.log 2 (3*U+1)+1)+1 by omega,pow_succ]
    omega
  have hp := Nat.pow_le_pow_left (show 2≤b by omega) (Nat.log 2 (3*U+1)+2)
  have hc : Nat.clog b (4*U+1)≤Nat.log 2 (3*U+1)+2 := Nat.clog_le_of_le_pow (hh.trans hp)
  unfold time clogTime
  omega

end ThreeSum.LightWeightedGlobalDigitLength
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/


