-- Prove2me | Definitions.hex_ec.hex_3e.Def_WSubmissionThreeSumLightCapacity
-- name    : WSubmissionThreeSumLightCapacity
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-14T07:35:09.934647+00:00
-- url     : https://prove2.me/theorems/ec3e453e-5d36-59cd-b431-a3b8f454549f
-- title:
--   W module Submission.ThreeSum.LightCapacity
-- statement:
--   Deterministic integer 3SUM in O(n^1.9202794081847461) word-RAM time: a single word-RAM program decides 3SUM on every instance, and for every kappa its running time is O(n^r) with r = 19202794081847461/10^16 on inputs of polynomial magnitude, for all sufficiently large word sizes. The internal threshold is 1920279408184742288378697551909589122/10^36, strictly below the stated rational. mvp593/math 3sum.
-- source:
--   mvp593/math 3sum/publish (Apache-2.0; Wang Jiong-han weighted cache, c0ldzy17/floration ternary construction, Wharton/Bojnal; benchmark Alman-Vassilevska Williams via Anthropic). Lean v4.33.1 native. Internal exponent 1920279408184742288378697551909589122/10^36; mission specialization at 19202794081847461/10^16 by norm_num.

import Definitions.hex_7a.hex_d3.Def_WSubmissionThreeSumKaratsubaInterface
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

/-!
# Computing the polynomial capacity in the benchmark language

This is the doubling loop used by the upstream `clog2` procedure, with its
power returned instead of its exponent. The actual machine therefore computes
the requested power-of-two capacity; the capacity is not supplied as advice.
-/

namespace ThreeSum.LightCapacity

open Light ThreeSum.KaratsubaInterface

variable {lim : Limits} {P : Program} {d : ℕ}

def body : Stmt :=
  .set 1 (k 0) ;;
  .set 2 (k 1) ;;
  .while (v 2 <' v 0) (
    .set 2 (v 2 +' v 2) ;;
    .set 1 (v 1 +' k 1)) ;;
  .set 0 (v 2)

def time (p : ℕ) : ℕ := 12 * Nat.clog 2 p + 10

theorem meets {pMain p : ℕ} (hmain : P[pMain]? = some body)
    (μ : ℕ → ℤ) (hp : 0 < p)
    (hword : ((2*p+1 : ℕ) : ℤ) ≤ lim.word) :
    Meets lim P pMain d [p] μ (time p)
      (fun r μ' => r = (capacity p : ℤ) ∧ μ' = μ) := by
  have hle := le_capacity p
  have hcap : (capacity p : ℤ) ≤ lim.word := by
    have hh : capacity p ≤ 2*p+1 := by have := capacity_lt_twice hp; omega
    have hhZ : (capacity p : ℤ) ≤ ((2*p+1 : ℕ) : ℤ) := by exact_mod_cast hh
    exact hhZ.trans hword
  unfold capacity at hle hcap ⊢
  refine Meets.of_body hmain ?_
  unfold body time
  (focus
    (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
    refine Ends.setToThen (0) ?_ ?_ ?_
    on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] <;> first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega)))
    on_goal -1 => (focus
                    try have := Std.space_le (by assumption)
                    try have := Std.const_le (by assumption)
                    simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
    try with_unfolding_none refine Ends.skip ?_)
  (focus
    (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
    refine Ends.setToThen (1) ?_ ?_ ?_
    on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] <;> first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega)))
    on_goal -1 => (focus
                    try have := Std.space_le (by assumption)
                    try have := Std.const_le (by assumption)
                    simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
    try with_unfolding_none refine Ends.skip ?_)
  refine Ends.next _ (Ends.whileBlock
    (fun i σ => σ = ⟨frame [p, i, (2^i : ℕ)], μ⟩)
    (Nat.clog 2 p) (by simp) ?round ?done le_rfl)
  case round =>
    rintro i _ hi rfl
    have hlt : 2^i < p := (Nat.lt_clog_iff_pow_lt (by norm_num)).1 hi
    have hip : i < p := lt_trans (Nat.lt_pow_self (by norm_num)) hlt
    rw [show 2^(i+1) = 2^i + 2^i by ring]
    generalize 2^i = q at hlt
    exact ⟨by (focus
                try have := Std.space_le (by assumption)
                try have := Std.const_le (by assumption)
                simp [Limits.Addr, abs_le, -abs_mul] <;> omega), by (focus
                               try have := Std.space_le (by assumption)
                               try have := Std.const_le (by assumption)
                               simp [Limits.Addr, abs_le, -abs_mul] <;> omega), by (focus
                                              try have := Std.space_le (by assumption)
                                              try have := Std.const_le (by assumption)
                                              simp [Limits.Addr, abs_le, -abs_mul] <;> omega),
      by simp [update_frame_setLocal]⟩
  case done =>
    rintro _ rfl
    generalize 2^Nat.clog 2 p = q at hle hcap ⊢
    refine ⟨by (focus
                 try have := Std.space_le (by assumption)
                 try have := Std.const_le (by assumption)
                 simp [Limits.Addr, abs_le, -abs_mul] <;> omega), by (focus
                                try have := Std.space_le (by assumption)
                                try have := Std.const_le (by assumption)
                                simp [Limits.Addr, abs_le, -abs_mul] <;> omega), ?_⟩
    (focus
      (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
      refine Ends.setToThen (q : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] <;> first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => (focus
                      try have := Std.space_le (by assumption)
                      try have := Std.const_le (by assumption)
                      simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
    exact ⟨rfl, rfl⟩

def program : Program := [body]

theorem program_meets {p : ℕ} (μ : ℕ → ℤ) (hp : 0 < p)
    (hword : ((2*p+1 : ℕ) : ℤ) ≤ lim.word) :
    Meets lim program 0 d [p] μ (time p)
      (fun r μ' => r = (capacity p : ℤ) ∧ μ' = μ) :=
  meets rfl μ hp hword

end ThreeSum.LightCapacity
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/


