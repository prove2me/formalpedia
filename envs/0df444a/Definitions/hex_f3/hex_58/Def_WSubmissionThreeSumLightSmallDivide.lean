-- Prove2me | Definitions.hex_f3.hex_58.Def_WSubmissionThreeSumLightSmallDivide
-- name    : WSubmissionThreeSumLightSmallDivide
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-14T06:39:25.852171+00:00
-- url     : https://prove2.me/theorems/f3584fbd-f123-5372-9816-f500a064d8d7
-- title:
--   W module Submission.ThreeSum.LightSmallDivide
-- statement:
--   Deterministic integer 3SUM in O(n^1.9202794081847461) word-RAM time: a single word-RAM program decides 3SUM on every instance, and for every kappa its running time is O(n^r) with r = 19202794081847461/10^16 on inputs of polynomial magnitude, for all sufficiently large word sizes. The internal threshold is 1920279408184742288378697551909589122/10^36, strictly below the stated rational. mvp593/math 3sum.
-- source:
--   mvp593/math 3sum/publish (Apache-2.0; Wang Jiong-han weighted cache, c0ldzy17/floration ternary construction, Wharton/Bojnal; benchmark Alman-Vassilevska Williams via Anthropic). Lean v4.33.1 native. Internal exponent 1920279408184742288378697551909589122/10^36; mission specialization at 19202794081847461/10^16 by norm_num.

import Definitions.hex_aa.hex_4a.Def_WSubmissionThreeSumApspLangLibLogs
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

/-!
# Exact natural quotient by a small counting loop

This helper is used for size parameters whose numerator is logarithmic in
the original input length. Its time is linear in the quotient, explicitly
charged below. A zero divisor returns zero, matching natural division.
-/

namespace ThreeSum.LightSmallDivide

open Light

variable {lim : Limits} {P : Program} {d : ℕ}

def body : Stmt :=
  .ite (k 0 <' v 1)
    (.set 2 (k 0) ;;
      .while ((v 2 +' k 1) *' v 1 ≤' v 0) (.set 2 (v 2 +' k 1)) ;;
      .set 0 (v 2))
    (.set 0 (k 0))

def time (a b : ℕ) : ℕ := 20*(a/b+1)+20

theorem meets {p a b : ℕ} (hp : P[p]? = some body) (μ : ℕ → ℤ)
    (hword : ((a+b+2 : ℕ) : ℤ) ≤ lim.word) :
    Meets lim P p d [a,b] μ (time a b)
      (fun r μ' => r = ((a/b : ℕ) : ℤ) ∧ μ' = μ) := by
  have hdiv : a/b ≤ a := Nat.div_le_self a b
  apply Meets.of_body hp
  unfold body time
  refine Ends.iteLast (fun hbZ => ?_) (fun hzeroZ => ?_)
  · have hbp : (0 : ℤ) < (b : ℤ) := by simpa using hbZ
    have hb : 0 < b := by exact_mod_cast hbp
    have hlast : a < (a/b+1)*b := by
      have hmod := Nat.mod_lt a hb
      have hsum := Nat.mod_add_div a b
      nlinarith
    have hprod : ∀ i ≤ a/b, (i+1)*b ≤ a+b := by
      intro i hi
      have hmul := Nat.mul_le_mul_right b hi
      have hh := Nat.div_mul_le_self a b
      nlinarith
    (focus
      (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
      refine Ends.setToThen (0 : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] <;> first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => (focus
                      try have := Std.space_le (by assumption)
                      try have := Std.const_le (by assumption)
                      simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
    refine Ends.next _ (Ends.whileBlock
      (fun i σ => σ = ⟨frame [a,b,i],μ⟩) (a/b) (by simp)
      ?round ?done le_rfl)
    case round =>
      rintro i _ hi rfl
      have hc : (i+1)*b ≤ a := by
        have hmul := Nat.mul_le_mul_right b (show i+1 ≤ a/b by omega)
        exact hmul.trans (Nat.div_mul_le_self a b)
      have hcZ : ((i : ℤ)+1)*(b : ℤ) ≤ (a : ℤ) := by exact_mod_cast hc
      have hnonneg : (0 : ℤ) ≤ ((i : ℤ)+1)*(b : ℤ) := by positivity
      exact ⟨by (focus
                  try have := Std.space_le (by assumption)
                  try have := Std.const_le (by assumption)
                  simp [Limits.Addr, abs_le, -abs_mul] <;> omega),by (focus
                                try have := Std.space_le (by assumption)
                                try have := Std.const_le (by assumption)
                                simp [Limits.Addr, abs_le, -abs_mul] <;> omega),by (focus
                                              try have := Std.space_le (by assumption)
                                              try have := Std.const_le (by assumption)
                                              simp [Limits.Addr, abs_le, -abs_mul] <;> omega),
        by simp [update_frame_setLocal]⟩
    case done =>
      rintro _ rfl
      have hstop : (a : ℤ) < ((a : ℤ)/(b : ℤ)+1)*(b : ℤ) := by exact_mod_cast hlast
      have hfit : (((a/b : ℕ) : ℤ)+1)*(b : ℤ) ≤ (a : ℤ)+(b : ℤ) := by
        exact_mod_cast hprod (a/b) le_rfl
      have hnonneg : (0 : ℤ) ≤ (((a/b : ℕ) : ℤ)+1)*(b : ℤ) := by positivity
      have hqnonneg : (0 : ℤ) ≤ (a : ℤ)/(b : ℤ) := by
        rw [← Int.natCast_ediv]
        exact Int.natCast_nonneg _
      have hfitInt : ((a : ℤ)/(b : ℤ)+1)*(b : ℤ) ≤ (a : ℤ)+(b : ℤ) := by
        exact_mod_cast hprod (a/b) le_rfl
      refine ⟨by (focus
                   try have := Std.space_le (by assumption)
                   try have := Std.const_le (by assumption)
                   simp [Limits.Addr, abs_le, -abs_mul] <;> omega),by (focus
                                 try have := Std.space_le (by assumption)
                                 try have := Std.const_le (by assumption)
                                 simp [Limits.Addr, abs_le, -abs_mul] <;> omega),?_⟩
      (focus
        (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
        refine Ends.setToThen (a/b : ℕ) ?_ ?_ ?_
        on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] <;> first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega)))
        on_goal -1 => (focus
                        try have := Std.space_le (by assumption)
                        try have := Std.const_le (by assumption)
                        simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
        try with_unfolding_none refine Ends.skip ?_)
      exact ⟨rfl,rfl⟩
  · have hbp : ¬(0 : ℤ) < (b : ℤ) := by simpa using hzeroZ
    have hb : b=0 := by omega
    subst b
    (focus
      (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
      refine Ends.setToThen (0 : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] <;> first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => (focus
                      try have := Std.space_le (by assumption)
                      try have := Std.const_le (by assumption)
                      simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
    exact ⟨by simp,rfl⟩

def program : Program := [body]

theorem program_meets {a b : ℕ} (μ : ℕ → ℤ)
    (hword : ((a+b+2 : ℕ) : ℤ) ≤ lim.word) :
    Meets lim program 0 d [a,b] μ (time a b)
      (fun r μ' => r = ((a/b : ℕ) : ℤ) ∧ μ' = μ) :=
  meets rfl μ hword

theorem time_bound (a b : ℕ) : time a b ≤ 20*a+40 := by
  have h := Nat.div_le_self a b
  unfold time
  omega

end ThreeSum.LightSmallDivide
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/


