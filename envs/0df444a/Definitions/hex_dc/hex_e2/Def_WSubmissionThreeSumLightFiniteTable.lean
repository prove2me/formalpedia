-- Prove2me | Definitions.hex_dc.hex_e2.Def_WSubmissionThreeSumLightFiniteTable
-- name    : WSubmissionThreeSumLightFiniteTable
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-14T07:23:59.44323+00:00
-- url     : https://prove2.me/theorems/dce2ea0d-d179-5e51-bb88-9400734421be
-- title:
--   W module Submission.ThreeSum.LightFiniteTable
-- statement:
--   Deterministic integer 3SUM in O(n^1.9202794081847461) word-RAM time: a single word-RAM program decides 3SUM on every instance, and for every kappa its running time is O(n^r) with r = 19202794081847461/10^16 on inputs of polynomial magnitude, for all sufficiently large word sizes. The internal threshold is 1920279408184742288378697551909589122/10^36, strictly below the stated rational. mvp593/math 3sum.
-- source:
--   mvp593/math 3sum/publish (Apache-2.0; Wang Jiong-han weighted cache, c0ldzy17/floration ternary construction, Wharton/Bojnal; benchmark Alman-Vassilevska Williams via Anthropic). Lean v4.33.1 native. Internal exponent 1920279408184742288378697551909589122/10^36; mission specialization at 19202794081847461/10^16 by norm_num.

import Definitions.hex_53.hex_1b.Def_WSubmissionThreeSumLightSubsetAddress
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

/-!
# Initialization of an arbitrary fixed finite table

The table is part of the finite program text.  The procedure writes every
entry using literal store instructions; no input-dependent advice is read.
-/

namespace ThreeSum.LightFiniteTable

open Light

variable {lim : Limits} {P : Program} {d : ℕ}

def stores : ℕ → List ℕ → Stmt
  | _, [] => .skip
  | offset, x :: xs => .store (v 0 +' k offset) (k x) ;; stores (offset+1) xs

theorem stores_ends (xs : List ℕ) (base offset : ℕ) (μ : ℕ → ℤ)
    (hw : (lim.space : ℤ) ≤ lim.word)
    (hspace : base+offset+xs.length ≤ lim.space)
    (hvalues : ∀ x ∈ xs, (x : ℤ) ≤ lim.word) :
    Ends lim P d (stores offset xs) ⟨frame [base],μ⟩ (5*xs.length)
      (fun σ => σ.loc=frame [base] ∧
        Seg σ.mem (base+offset) (xs.map (fun (x : ℕ) => (x : ℤ))) ∧
        SameOutside μ σ.mem (base+offset) xs.length) := by
  induction xs generalizing offset μ with
  | nil =>
    exact Ends.skip ⟨rfl,Seg.nil,SameOutside.refl⟩
  | cons x xs ih =>
    have haddr : base+offset < lim.space := by simp only [List.length_cons] at hspace; omega
    have haddrWord : ((base+offset : ℕ) : ℤ) ≤ lim.word := by
      exact (show ((base+offset : ℕ) : ℤ) ≤ (lim.space : ℤ) by exact_mod_cast (Nat.le_of_lt haddr)).trans hw
    have hoffWord : (offset : ℤ) ≤ lim.word := by
      have hle : (offset : ℤ) ≤ ((base+offset : ℕ) : ℤ) := by omega
      exact hle.trans haddrWord
    have hxWord := hvalues x (by simp)
    rw [stores]
    refine Ends.seq 5 (5*xs.length) ?_ (by simp; omega)
    refine Ends.storeTo (base+offset) (x : ℤ) ?_
      (by (focus
            try have := Std.space_le (by assumption)
            try have := Std.const_le (by assumption)
            simp [Limits.Addr, abs_le, -abs_mul, haddrWord,hoffWord,hxWord,haddr] <;> omega)) (by (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] <;> first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega))))
    · have hh := ih (offset+1) (Function.update μ (base+offset) (x : ℤ))
        (by simp only [List.length_cons] at hspace; omega)
        (fun y hy => hvalues y (by simp [hy]))
      apply hh.mono le_rfl
      rintro σ ⟨hloc,hseg,hsame⟩
      refine ⟨hloc,?_,?_⟩
      · rw [List.map_cons,seg_cons]
        constructor
        · have ha := hsame (base+offset) (Or.inl (by omega))
          simpa using ha
        · simpa only [Nat.add_assoc] using hseg
      · intro a ha
        have houtside : a < base+(offset+1) ∨ base+(offset+1)+xs.length ≤ a := by
          simp only [List.length_cons] at ha
          omega
        rw [hsame a houtside]
        exact Function.update_of_ne (by simp only [List.length_cons] at ha; omega) _ _

def body (xs : List ℕ) : Stmt := stores 0 xs ;; .set 0 (k xs.length)

theorem meets {p : ℕ} {xs : List ℕ} (hprog : P[p]? = some (body xs))
    (base : ℕ) (μ : ℕ → ℤ) (hw : (lim.space : ℤ) ≤ lim.word)
    (hspace : base+xs.length ≤ lim.space)
    (hvalues : ∀ x ∈ xs, (x : ℤ) ≤ lim.word) :
    Meets lim P p d [base] μ (5*xs.length+2)
      (fun r ν => r=(xs.length : ℤ) ∧
        Seg ν base (xs.map (fun (x : ℕ) => (x : ℤ))) ∧
        SameOutside μ ν base xs.length) := by
  have hlenWord : (xs.length : ℤ) ≤ lim.word := by
    exact (show (xs.length : ℤ) ≤ (lim.space : ℤ) by exact_mod_cast (show xs.length ≤ lim.space by omega)).trans hw
  apply Meets.of_body hprog
  unfold body
  refine Ends.seq (5*xs.length) 2 ?_ le_rfl
  have hh := stores_ends (P := P) (d := d) xs base 0 μ hw (by simpa using hspace) hvalues
  apply hh.mono le_rfl
  rintro σ ⟨hloc,hseg,hsame⟩
  cases σ with
  | mk loc mem =>
    dsimp only at hloc hseg hsame ⊢
    subst loc
    (focus
      (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
      refine Ends.setToThen (xs.length : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] <;> first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => (focus
                      try have := Std.space_le (by assumption)
                      try have := Std.const_le (by assumption)
                      simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
    exact ⟨rfl,by simpa using hseg,by simpa using hsame⟩

def program (xs : List ℕ) : Program := [body xs]

theorem program_meets (xs : List ℕ) (base : ℕ) (μ : ℕ → ℤ)
    (hw : (lim.space : ℤ) ≤ lim.word)
    (hspace : base+xs.length ≤ lim.space)
    (hvalues : ∀ x ∈ xs, (x : ℤ) ≤ lim.word) :
    Meets lim (program xs) 0 d [base] μ (5*xs.length+2)
      (fun r ν => r=(xs.length : ℤ) ∧
        Seg ν base (xs.map (fun (x : ℕ) => (x : ℤ))) ∧
        SameOutside μ ν base xs.length) :=
  meets rfl base μ hw hspace hvalues

end ThreeSum.LightFiniteTable
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/


