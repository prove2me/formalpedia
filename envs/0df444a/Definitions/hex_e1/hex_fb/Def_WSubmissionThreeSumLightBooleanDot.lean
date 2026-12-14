-- Prove2me | Definitions.hex_e1.hex_fb.Def_WSubmissionThreeSumLightBooleanDot
-- name    : WSubmissionThreeSumLightBooleanDot
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-14T07:16:11.117495+00:00
-- url     : https://prove2.me/theorems/e1fbd49f-9e89-5c20-879e-8004ede41abf
-- title:
--   W module Submission.ThreeSum.LightBooleanDot
-- statement:
--   Deterministic integer 3SUM in O(n^1.9202794081847461) word-RAM time: a single word-RAM program decides 3SUM on every instance, and for every kappa its running time is O(n^r) with r = 19202794081847461/10^16 on inputs of polynomial magnitude, for all sufficiently large word sizes. The internal threshold is 1920279408184742288378697551909589122/10^36, strictly below the stated rational. mvp593/math 3sum.
-- source:
--   mvp593/math 3sum/publish (Apache-2.0; Wang Jiong-han weighted cache, c0ldzy17/floration ternary construction, Wharton/Bojnal; benchmark Alman-Vassilevska Williams via Anthropic). Lean v4.33.1 native. Internal exponent 1920279408184742288378697551909589122/10^36; mission specialization at 19202794081847461/10^16 by norm_num.

import Definitions.hex_fe.hex_42.Def_WSubmissionThreeSumLightArray
import Mathlib.Algebra.Order.BigOperators.Group.Finset
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

/-!
# A checked Boolean inner product

The local-cover search uses this literal memory scan to count targets
covered by a candidate and still active. No set-cardinality oracle is an
instruction of the program.
-/

namespace ThreeSum.LightBooleanDot

open Light Finset
open scoped BigOperators

def dot (f g : ℕ → ℕ) (n : ℕ) : ℕ := ∑ i ∈ range n, f i * g i

theorem dot_zero (f g : ℕ → ℕ) : dot f g 0 = 0 := by simp [dot]

theorem dot_succ (f g : ℕ → ℕ) (j : ℕ) :
    dot f g (j+1) = dot f g j + f j*g j := sum_range_succ _ _

theorem dot_le (f g : ℕ → ℕ) {n j : ℕ}
    (hf : ∀ i < n, f i ≤ 1) (hg : ∀ i < n, g i ≤ 1) (hj : j ≤ n) :
    dot f g j ≤ j := by
  unfold dot
  calc
    _ ≤ ∑ _i ∈ range j, 1 := by
      apply sum_le_sum
      intro i hi
      have hin : i < n := (mem_range.mp hi).trans_le hj
      exact (Nat.mul_le_mul (hf i hin) (hg i hin)).trans (by decide)
    _ = j := by simp

def loopBody : Stmt :=
  .set 3 (v 3 +' M (v 0 +' v 4) *' M (v 1 +' v 4))

def body : Stmt :=
  .set 3 (k 0) ;;
  .for 4 (v 2) loopBody ;;
  .set 0 (v 3)

def time (n : ℕ) : ℕ := 32*n+20

variable {lim : Limits} {P : Program} {d : ℕ}

theorem meets {p : ℕ} (hp : P[p]? = some body)
    {μ : ℕ → ℤ} {srcA srcB n : ℕ} (f g : ℕ → ℕ)
    (hw : (lim.space : ℤ) ≤ lim.word)
    (hA : srcA+n ≤ lim.space) (hB : srcB+n ≤ lim.space)
    (hreadA : ∀ i < n, μ (srcA+i) = (f i : ℤ))
    (hreadB : ∀ i < n, μ (srcB+i) = (g i : ℤ))
    (hf : ∀ i < n, f i ≤ 1) (hg : ∀ i < n, g i ≤ 1)
    (hword : (1 : ℤ) ≤ lim.word) :
    Meets lim P p d [srcA,srcB,n] μ (time n)
      (fun r μ' => r = (dot f g n : ℤ) ∧ μ' = μ) := by
  apply Meets.of_body hp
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
  refine Ends.pieceThen (Ends.for (T := 32*n+6)
    (Q := fun σ => σ = ⟨frame [(srcA : ℤ),srcB,n,dot f g n,n],μ⟩)
    (fun j σ => σ = ⟨frame [(srcA : ℤ),srcB,n,dot f g j,j],μ⟩)
    n 24 ?_ ?_ ?_ ?_ (hT := by (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] <;> first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega))))) ?_
  · simp [dot_zero,update_frame_setLocal]
  · rintro j _ hj _ rfl
    have ha := hreadA j hj
    have hb := hreadB j hj
    have hf' := hf j hj
    have hg' := hg j hj
    have hm : f j*g j ≤ 1 := (Nat.mul_le_mul hf' hg').trans (by decide)
    have hmZ : (f j : ℤ)*g j ≤ 1 := by exact_mod_cast hm
    have hn : (0 : ℤ) ≤ (f j : ℤ)*g j := by positivity
    have hs := dot_le f g hf hg (j := j+1) (by omega)
    have hsZ : (dot f g (j+1) : ℤ) ≤ lim.word := by
      have hsn : dot f g (j+1) ≤ lim.space := by omega
      exact (by exact_mod_cast hsn : (dot f g (j+1) : ℤ) ≤ lim.space).trans hw
    have hsCast : (dot f g j : ℤ)+(f j : ℤ)*g j = dot f g (j+1) := by
      simp [dot_succ]
    unfold loopBody
    refine Ends.setLast ?_ (hs := by (focus
                                       try have := Std.space_le (by assumption)
                                       try have := Std.const_le (by assumption)
                                       simp [Limits.Addr, abs_le, -abs_mul, ha,hb,hsCast] <;> omega)) (hT := by (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] <;> first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega))))
    simp [ha,hb,hsCast,update_frame_setLocal]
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
      refine Ends.setToThen (dot f g n) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] <;> first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => (focus
                      try have := Std.space_le (by assumption)
                      try have := Std.const_le (by assumption)
                      simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
    exact ⟨rfl,rfl⟩

def program : Program := [body]

theorem program_meets
    {μ : ℕ → ℤ} {srcA srcB n : ℕ} (f g : ℕ → ℕ)
    (hw : (lim.space : ℤ) ≤ lim.word)
    (hA : srcA+n ≤ lim.space) (hB : srcB+n ≤ lim.space)
    (hreadA : ∀ i < n, μ (srcA+i) = (f i : ℤ))
    (hreadB : ∀ i < n, μ (srcB+i) = (g i : ℤ))
    (hf : ∀ i < n, f i ≤ 1) (hg : ∀ i < n, g i ≤ 1)
    (hword : (1 : ℤ) ≤ lim.word) :
    Meets lim program 0 d [srcA,srcB,n] μ (time n)
      (fun r μ' => r = (dot f g n : ℤ) ∧ μ' = μ) :=
  meets rfl f g hw hA hB hreadA hreadB hf hg hword

end ThreeSum.LightBooleanDot
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/


