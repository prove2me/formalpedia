-- Prove2me | Definitions.hex_25.hex_c6.Def_WSubmissionThreeSumLightLookupSum
-- name    : WSubmissionThreeSumLightLookupSum
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-14T07:34:56.173947+00:00
-- url     : https://prove2.me/theorems/25c67d51-58e1-5e87-8e87-b3627fe267a8
-- title:
--   W module Submission.ThreeSum.LightLookupSum
-- statement:
--   Deterministic integer 3SUM in O(n^1.9202794081847461) word-RAM time: a single word-RAM program decides 3SUM on every instance, and for every kappa its running time is O(n^r) with r = 19202794081847461/10^16 on inputs of polynomial magnitude, for all sufficiently large word sizes. The internal threshold is 1920279408184742288378697551909589122/10^36, strictly below the stated rational. mvp593/math 3sum.
-- source:
--   mvp593/math 3sum/publish (Apache-2.0; Wang Jiong-han weighted cache, c0ldzy17/floration ternary construction, Wharton/Bojnal; benchmark Alman-Vassilevska Williams via Anthropic). Lean v4.33.1 native. Internal exponent 1920279408184742288378697551909589122/10^36; mission specialization at 19202794081847461/10^16 by norm_num.

import Definitions.hex_fe.hex_42.Def_WSubmissionThreeSumLightArray
import Mathlib.Algebra.Order.BigOperators.Group.Finset
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

/-!
# Summing an array of indirect nonnegative table lookups

The program reads each key once and adds its table entry to a word-sized
accumulator. The contract counts the loop, address arithmetic, both loads,
and additions. It does not change memory.
-/

namespace ThreeSum.LightLookupSum

open Light Finset
open scoped BigOperators

def prefixSum (f : ℕ → ℕ) (key : ℕ → ℕ) (n : ℕ) : ℕ :=
  ∑ i ∈ range n, f (key i)

theorem prefixSum_zero (f key : ℕ → ℕ) : prefixSum f key 0 = 0 := by
  simp [prefixSum]

theorem prefixSum_succ (f key : ℕ → ℕ) (j : ℕ) :
    prefixSum f key (j+1) = prefixSum f key j + f (key j) := by
  exact sum_range_succ _ _

theorem prefixSum_le (f key : ℕ → ℕ) {n B j : ℕ}
    (hvalue : ∀ i < n, f (key i) ≤ B) (hj : j ≤ n) :
    prefixSum f key j ≤ j*B := by
  unfold prefixSum
  calc
    _ ≤ ∑ _i ∈ range j, B := sum_le_sum fun i hi => hvalue i (by
      have := mem_range.mp hi
      omega)
    _ = _ := by simp

def loopBody : Stmt :=
  .set 4 (v 4 +' M (v 1 +' M (v 0 +' v 5)))

/-- Arguments: key array, value table, number of keys, table length. -/
def body : Stmt :=
  .set 4 (k 0) ;;
  .for 5 (v 2) loopBody ;;
  .set 0 (v 4)

def time (n : ℕ) : ℕ := 24*n+20

variable {lim : Limits} {P : Program} {d : ℕ}

theorem meets {pThis : ℕ} (hThis : P[pThis]? = some body)
    {μ : ℕ → ℤ} {keys table n p B : ℕ} (key f : ℕ → ℕ)
    (hw : (lim.space : ℤ) ≤ lim.word)
    (hkeys : keys+n ≤ lim.space) (htable : table+p ≤ lim.space)
    (hkey : ∀ i < n, μ (keys+i) = (key i : ℤ))
    (hrange : ∀ i < n, key i < p)
    (hread : ∀ r < p, μ (table+r) = (f r : ℤ))
    (hvalue : ∀ r < p, f r ≤ B)
    (hword : (n*B : ℕ) ≤ lim.word) :
    Meets lim P pThis d [keys, table, n, p] μ (time n)
      fun r μ' => r = (prefixSum f key n : ℤ) ∧ μ' = μ := by
  have hv : ∀ i < n, f (key i) ≤ B := fun i hi => hvalue (key i) (hrange i hi)
  apply Meets.of_body hThis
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
  refine Ends.pieceThen (Ends.for (T := 24*n+6)
    (Q := fun σ => σ = ⟨frame [(keys : ℤ), table, n, p, prefixSum f key n, n], μ⟩)
    (fun j σ => σ = ⟨frame [(keys : ℤ), table, n, p, prefixSum f key j, j], μ⟩)
    n 16 ?_ ?_ ?_ ?_ (hT := by (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] <;> first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega))))) ?_
  · simp [prefixSum_zero, update_frame_setLocal]
  · rintro j _ hj _ rfl
    have hkr := hrange j hj
    have hkeyread := hkey j hj
    have htread := hread (key j) hkr
    have hsum := prefixSum_le f key hv (j := j+1) (by omega)
    have hsumword : (prefixSum f key (j+1) : ℤ) ≤ lim.word := by
      have hmul : (j+1)*B ≤ n*B := Nat.mul_le_mul_right B (by omega)
      exact (by exact_mod_cast hsum.trans hmul :
        (prefixSum f key (j+1) : ℤ) ≤ (n*B : ℕ)).trans hword
    have hsumcast : (prefixSum f key j : ℤ) + f (key j) = prefixSum f key (j+1) := by
      rw [prefixSum_succ, Nat.cast_add]
    unfold loopBody
    refine Ends.setLast ?_ (hs := by (focus
                                       try have := Std.space_le (by assumption)
                                       try have := Std.const_le (by assumption)
                                       simp [Limits.Addr, abs_le, -abs_mul, hkeyread, htread, hsumcast] <;> omega))
      (hT := by (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] <;> first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega))))
    simp [hkeyread, htread, hsumcast, update_frame_setLocal]
  · intro σ hcounter hshape
    exact hshape
  · rintro j _ hj _ rfl
    (focus
      try have := Std.space_le (by assumption)
      try have := Std.const_le (by assumption)
      simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
  · intro σ hshape
    rw [hshape]
    (focus
      (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
      refine Ends.setToThen (prefixSum f key n) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] <;> first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => (focus
                      try have := Std.space_le (by assumption)
                      try have := Std.const_le (by assumption)
                      simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
    exact ⟨rfl, rfl⟩

def program : Program := [body]

theorem program_meets
    {μ : ℕ → ℤ} {keys table n p B : ℕ} (key f : ℕ → ℕ)
    (hw : (lim.space : ℤ) ≤ lim.word)
    (hkeys : keys+n ≤ lim.space) (htable : table+p ≤ lim.space)
    (hkey : ∀ i < n, μ (keys+i) = (key i : ℤ))
    (hrange : ∀ i < n, key i < p)
    (hread : ∀ r < p, μ (table+r) = (f r : ℤ))
    (hvalue : ∀ r < p, f r ≤ B)
    (hword : (n*B : ℕ) ≤ lim.word) :
    Meets lim program 0 d [keys, table, n, p] μ (time n)
      (fun r μ' => r = (prefixSum f key n : ℤ) ∧ μ' = μ) :=
  meets rfl key f hw hkeys htable hkey hrange hread hvalue hword

end ThreeSum.LightLookupSum
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/


