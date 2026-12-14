-- Prove2me | Definitions.hex_3c.hex_17.Def_WSubmissionThreeSumLightTernaryCell
-- name    : WSubmissionThreeSumLightTernaryCell
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-14T06:50:58.202691+00:00
-- url     : https://prove2.me/theorems/3c17e88d-25e8-54f5-8e88-d2acbc5747ea
-- title:
--   W module Submission.ThreeSum.LightTernaryCell
-- statement:
--   Deterministic integer 3SUM in O(n^1.9202794081847461) word-RAM time: a single word-RAM program decides 3SUM on every instance, and for every kappa its running time is O(n^r) with r = 19202794081847461/10^16 on inputs of polynomial magnitude, for all sufficiently large word sizes. The internal threshold is 1920279408184742288378697551909589122/10^36, strictly below the stated rational. mvp593/math 3sum.
-- source:
--   mvp593/math 3sum/publish (Apache-2.0; Wang Jiong-han weighted cache, c0ldzy17/floration ternary construction, Wharton/Bojnal; benchmark Alman-Vassilevska Williams via Anthropic). Lean v4.33.1 native. Internal exponent 1920279408184742288378697551909589122/10^36; mission specialization at 19202794081847461/10^16 by norm_num.

import Definitions.hex_fe.hex_42.Def_WSubmissionThreeSumLightArray
import Definitions.hex_b9.hex_89.Def_WSubmissionThreeSumTernaryQuery
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

/-!
# Actual RAM kernels for compressed ternary cells

The addresses are arguments computed by the surrounding compact-bank address
procedure. These kernels perform the value reads and exact three-state
arithmetic in the benchmark language, with constant cost. No transform value
is evaluated as an abstract machine operation.
-/

namespace ThreeSum.LightTernaryCell

open Light ThreeSum.TernaryQuery

variable {lim : Limits} {P : Program} {d : ℕ}

/-- Arguments: requested digit and addresses of digit-zero/one/two values. -/
def zetaBody : Stmt :=
  .ite (v 0 =' k 0) (.set 0 (M (v 1)))
    (.ite (v 0 =' k 1) (.set 0 (M (v 1) +' M (v 2)))
      (.set 0 (M (v 1) +' k 2 *' M (v 2) +' M (v 3))))

def inverseBody : Stmt :=
  .ite (v 0 =' k 0) (.set 0 (M (v 1)))
    (.ite (v 0 =' k 1) (.set 0 (M (v 2) -' M (v 1)))
      (.set 0 (M (v 3) -' k 2 *' M (v 2) +' M (v 1))))

def time : ℕ := 80

theorem zeta_meets {p : ℕ} (hp : P[p]? = some zetaBody)
    {μ : ℕ → ℤ} {a0 a1 a2 U : ℕ} (q : Fin 3) (f : Fin 3 → ℤ)
    (hw : (lim.space : ℤ) ≤ lim.word)
    (h0 : a0 < lim.space) (h1 : a1 < lim.space) (h2 : a2 < lim.space)
    (hr0 : μ a0 = f 0) (hr1 : μ a1 = f 1) (hr2 : μ a2 = f 2)
    (hf : ∀ e, |f e| ≤ U) (hword : 4 * (U : ℤ) + 3 ≤ lim.word) :
    Meets lim P p d [q.val,a0,a1,a2] μ time
      (fun r μ' => r = zetaDigit f q ∧ μ' = μ) := by
  have hb0 := abs_le.mp (hf 0)
  have hb1 := abs_le.mp (hf 1)
  have hb2 := abs_le.mp (hf 2)
  apply Meets.of_body hp
  unfold zetaBody time
  fin_cases q
  · refine Ends.iteLast (fun hc => ?_) (fun hc => ?_) (by (focus
                                                            try have := Std.space_le (by assumption)
                                                            try have := Std.const_le (by assumption)
                                                            simp [Limits.Addr, abs_le, -abs_mul] <;> omega))
    · (focus
      (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
      refine Ends.setToThen (f 0) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hr0] <;> first | omega | (ring_nf; omega)) | omega | (simp [hr0] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => (focus
                      try have := Std.space_le (by assumption)
                      try have := Std.const_le (by assumption)
                      simp [Limits.Addr, abs_le, -abs_mul, hr0] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
      exact ⟨by simp [zetaDigit], rfl⟩
    · exfalso
      exact hc (by simp)
  · refine Ends.iteLast (fun hc => ?_) (fun hc => ?_) (by (focus
                                                            try have := Std.space_le (by assumption)
                                                            try have := Std.const_le (by assumption)
                                                            simp [Limits.Addr, abs_le, -abs_mul] <;> omega))
    · exfalso
      norm_num at hc
    · refine Ends.iteLast (fun hc => ?_) (fun hc => ?_) (by (focus
                                                              try have := Std.space_le (by assumption)
                                                              try have := Std.const_le (by assumption)
                                                              simp [Limits.Addr, abs_le, -abs_mul] <;> omega))
      · (focus
        (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
        refine Ends.setToThen (f 0 + f 1) ?_ ?_ ?_
        on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hr0,hr1] <;> first | omega | (ring_nf; omega)) | omega | (simp [hr0,hr1] <;> first | omega | (ring_nf; omega)))
        on_goal -1 => (focus
                        try have := Std.space_le (by assumption)
                        try have := Std.const_le (by assumption)
                        simp [Limits.Addr, abs_le, -abs_mul, hr0,hr1] <;> omega)
        try with_unfolding_none refine Ends.skip ?_)
        exact ⟨by simp [zetaDigit], rfl⟩
      · exfalso
        exact hc (by simp)
  · refine Ends.iteLast (fun hc => ?_) (fun hc => ?_) (by (focus
                                                            try have := Std.space_le (by assumption)
                                                            try have := Std.const_le (by assumption)
                                                            simp [Limits.Addr, abs_le, -abs_mul] <;> omega))
    · exfalso
      norm_num at hc
    · refine Ends.iteLast (fun hc => ?_) (fun hc => ?_) (by (focus
                                                              try have := Std.space_le (by assumption)
                                                              try have := Std.const_le (by assumption)
                                                              simp [Limits.Addr, abs_le, -abs_mul] <;> omega))
      · exfalso
        norm_num at hc
      · (focus
        (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
        refine Ends.setToThen (f 0 + 2 * f 1 + f 2) ?_ ?_ ?_
        on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hr0,hr1,hr2] <;> first | omega | (ring_nf; omega)) | omega | (simp [hr0,hr1,hr2] <;> first | omega | (ring_nf; omega)))
        on_goal -1 => (focus
                        try have := Std.space_le (by assumption)
                        try have := Std.const_le (by assumption)
                        simp [Limits.Addr, abs_le, -abs_mul, hr0,hr1,hr2] <;> omega)
        try with_unfolding_none refine Ends.skip ?_)
        exact ⟨by simp [zetaDigit, Fin.ext_iff], rfl⟩

theorem inverse_meets {p : ℕ} (hp : P[p]? = some inverseBody)
    {μ : ℕ → ℤ} {a0 a1 a2 U : ℕ} (q : Fin 3) (f : Fin 3 → ℤ)
    (hw : (lim.space : ℤ) ≤ lim.word)
    (h0 : a0 < lim.space) (h1 : a1 < lim.space) (h2 : a2 < lim.space)
    (hr0 : μ a0 = f 0) (hr1 : μ a1 = f 1) (hr2 : μ a2 = f 2)
    (hf : ∀ e, |f e| ≤ U) (hword : 4 * (U : ℤ) + 3 ≤ lim.word) :
    Meets lim P p d [q.val,a0,a1,a2] μ time
      (fun r μ' => r = inverseDigit f q ∧ μ' = μ) := by
  have hb0 := abs_le.mp (hf 0)
  have hb1 := abs_le.mp (hf 1)
  have hb2 := abs_le.mp (hf 2)
  apply Meets.of_body hp
  unfold inverseBody time
  fin_cases q
  · refine Ends.iteLast (fun hc => ?_) (fun hc => ?_) (by (focus
                                                            try have := Std.space_le (by assumption)
                                                            try have := Std.const_le (by assumption)
                                                            simp [Limits.Addr, abs_le, -abs_mul] <;> omega))
    · (focus
      (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
      refine Ends.setToThen (f 0) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hr0] <;> first | omega | (ring_nf; omega)) | omega | (simp [hr0] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => (focus
                      try have := Std.space_le (by assumption)
                      try have := Std.const_le (by assumption)
                      simp [Limits.Addr, abs_le, -abs_mul, hr0] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
      exact ⟨by simp [inverseDigit], rfl⟩
    · exfalso
      exact hc (by simp)
  · refine Ends.iteLast (fun hc => ?_) (fun hc => ?_) (by (focus
                                                            try have := Std.space_le (by assumption)
                                                            try have := Std.const_le (by assumption)
                                                            simp [Limits.Addr, abs_le, -abs_mul] <;> omega))
    · exfalso
      norm_num at hc
    · refine Ends.iteLast (fun hc => ?_) (fun hc => ?_) (by (focus
                                                              try have := Std.space_le (by assumption)
                                                              try have := Std.const_le (by assumption)
                                                              simp [Limits.Addr, abs_le, -abs_mul] <;> omega))
      · (focus
        (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
        refine Ends.setToThen (f 1 - f 0) ?_ ?_ ?_
        on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hr0,hr1] <;> first | omega | (ring_nf; omega)) | omega | (simp [hr0,hr1] <;> first | omega | (ring_nf; omega)))
        on_goal -1 => (focus
                        try have := Std.space_le (by assumption)
                        try have := Std.const_le (by assumption)
                        simp [Limits.Addr, abs_le, -abs_mul, hr0,hr1] <;> omega)
        try with_unfolding_none refine Ends.skip ?_)
        exact ⟨by simp [inverseDigit], rfl⟩
      · exfalso
        exact hc (by simp)
  · refine Ends.iteLast (fun hc => ?_) (fun hc => ?_) (by (focus
                                                            try have := Std.space_le (by assumption)
                                                            try have := Std.const_le (by assumption)
                                                            simp [Limits.Addr, abs_le, -abs_mul] <;> omega))
    · exfalso
      norm_num at hc
    · refine Ends.iteLast (fun hc => ?_) (fun hc => ?_) (by (focus
                                                              try have := Std.space_le (by assumption)
                                                              try have := Std.const_le (by assumption)
                                                              simp [Limits.Addr, abs_le, -abs_mul] <;> omega))
      · exfalso
        norm_num at hc
      · (focus
        (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
        refine Ends.setToThen (f 2 - 2 * f 1 + f 0) ?_ ?_ ?_
        on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hr0,hr1,hr2] <;> first | omega | (ring_nf; omega)) | omega | (simp [hr0,hr1,hr2] <;> first | omega | (ring_nf; omega)))
        on_goal -1 => (focus
                        try have := Std.space_le (by assumption)
                        try have := Std.const_le (by assumption)
                        simp [Limits.Addr, abs_le, -abs_mul, hr0,hr1,hr2] <;> omega)
        try with_unfolding_none refine Ends.skip ?_)
        exact ⟨by simp [inverseDigit, Fin.ext_iff], rfl⟩

def program : Program := [zetaBody, inverseBody]

theorem program_zeta_meets {μ : ℕ → ℤ} {a0 a1 a2 U : ℕ}
    (q : Fin 3) (f : Fin 3 → ℤ)
    (hw : (lim.space : ℤ) ≤ lim.word)
    (h0 : a0 < lim.space) (h1 : a1 < lim.space) (h2 : a2 < lim.space)
    (hr0 : μ a0 = f 0) (hr1 : μ a1 = f 1) (hr2 : μ a2 = f 2)
    (hf : ∀ e, |f e| ≤ U) (hword : 4 * (U : ℤ) + 3 ≤ lim.word) :
    Meets lim program 0 d [q.val,a0,a1,a2] μ time
      (fun r μ' => r = zetaDigit f q ∧ μ' = μ) :=
  zeta_meets rfl q f hw h0 h1 h2 hr0 hr1 hr2 hf hword

theorem program_inverse_meets {μ : ℕ → ℤ} {a0 a1 a2 U : ℕ}
    (q : Fin 3) (f : Fin 3 → ℤ)
    (hw : (lim.space : ℤ) ≤ lim.word)
    (h0 : a0 < lim.space) (h1 : a1 < lim.space) (h2 : a2 < lim.space)
    (hr0 : μ a0 = f 0) (hr1 : μ a1 = f 1) (hr2 : μ a2 = f 2)
    (hf : ∀ e, |f e| ≤ U) (hword : 4 * (U : ℤ) + 3 ≤ lim.word) :
    Meets lim program 1 d [q.val,a0,a1,a2] μ time
      (fun r μ' => r = inverseDigit f q ∧ μ' = μ) :=
  inverse_meets rfl q f hw h0 h1 h2 hr0 hr1 hr2 hf hword

end ThreeSum.LightTernaryCell
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/


