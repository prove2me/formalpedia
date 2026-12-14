-- Prove2me | Definitions.hex_bf.hex_d6.Def_WSubmissionThreeSumLightRadixDigit
-- name    : WSubmissionThreeSumLightRadixDigit
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-14T07:16:24.824616+00:00
-- url     : https://prove2.me/theorems/bfd692c4-afee-5141-8b1a-005e1c39b450
-- title:
--   W module Submission.ThreeSum.LightRadixDigit
-- statement:
--   Deterministic integer 3SUM in O(n^1.9202794081847461) word-RAM time: a single word-RAM program decides 3SUM on every instance, and for every kappa its running time is O(n^r) with r = 19202794081847461/10^16 on inputs of polynomial magnitude, for all sufficiently large word sizes. The internal threshold is 1920279408184742288378697551909589122/10^36, strictly below the stated rational. mvp593/math 3sum.
-- source:
--   mvp593/math 3sum/publish (Apache-2.0; Wang Jiong-han weighted cache, c0ldzy17/floration ternary construction, Wharton/Bojnal; benchmark Alman-Vassilevska Williams via Anthropic). Lean v4.33.1 native. Internal exponent 1920279408184742288378697551909589122/10^36; mission specialization at 19202794081847461/10^16 by norm_num.

import Definitions.hex_f3.hex_58.Def_WSubmissionThreeSumLightSmallDivide
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

/-! # An actual radix digit using two local counting divisions -/

namespace ThreeSum.LightRadixDigit

open Light

def body (pDivide : ℕ) : Stmt :=
  .call pDivide [v 0,v 1] 3 ;;
  .call pDivide [v 3,v 2] 4 ;;
  .set 0 (v 3 -' v 4 *' v 2)

def time (k : ℕ) : ℕ := 40*(k+1)+100
def word (k b p : ℕ) : ℕ := 4*(k+b+p+2)

variable {lim : Limits} {P : Program} {d : ℕ}

theorem meets {pMain pDivide k b p : ℕ}
    (hmain : P[pMain]? = some (body pDivide))
    (hdivide : P[pDivide]? = some LightSmallDivide.body) (μ : ℕ → ℤ)
    (hd : d < lim.depth) (hword : (word k b p : ℤ) ≤ lim.word) :
    Meets lim P pMain d [k,b,p] μ (time k)
      (fun r μ' => r = (((k/b)%p : ℕ) : ℤ) ∧ μ'=μ) := by
  have hq : k/b ≤ k := Nat.div_le_self k b
  have hq2 : (k/b)/p ≤ k/b := Nat.div_le_self (k/b) p
  have hprod : ((k/b)/p)*p ≤ k/b := Nat.div_mul_le_self (k/b) p
  have hbudget (x : ℕ) (hx : x ≤ word k b p) : (x : ℤ) ≤ lim.word :=
    (Int.ofNat_le.mpr hx).trans hword
  have hw1 := hbudget (k+b+2) (by unfold word; omega)
  have hw2 := hbudget (k/b+p+2) (by unfold word; omega)
  have hkWord := hbudget k (by unfold word; omega)
  have hbWord := hbudget b (by unfold word; omega)
  have hpWord := hbudget p (by unfold word; omega)
  have hqWord := hbudget (k/b) (by unfold word; omega)
  have hq2Word := hbudget ((k/b)/p) (by unfold word; omega)
  have hprodWord : (((k/b)/p : ℕ) : ℤ)*(p : ℤ) ≤ lim.word := by
    exact (by exact_mod_cast hprod : (((k/b)/p : ℕ) : ℤ)*(p : ℤ) ≤ (k/b : ℕ)).trans hqWord
  have hprodNonneg : (0 : ℤ) ≤ (((k/b)/p : ℕ) : ℤ)*(p : ℤ) := by positivity
  have hrem : ((k/b : ℕ) : ℤ)-(((k/b)/p : ℕ) : ℤ)*p = (((k/b)%p : ℕ) : ℤ) := by
    have hh := Nat.mod_add_div (k/b) p
    have he : (k/b)%p+((k/b)/p)*p=k/b := by simpa only [Nat.mul_comm] using hh
    exact_mod_cast (by omega : k/b-((k/b)/p)*p=(k/b)%p)
  have hprodIntWord : (k : ℤ)/(b : ℤ)/(p : ℤ)*(p : ℤ) ≤ lim.word := by
    simpa only [Int.natCast_ediv] using hprodWord
  have hprodIntNonneg : (0 : ℤ) ≤ (k : ℤ)/(b : ℤ)/(p : ℤ)*(p : ℤ) := by
    simpa only [Int.natCast_ediv] using hprodNonneg
  have hremInt : (k : ℤ)/(b : ℤ)-(k : ℤ)/(b : ℤ)/(p : ℤ)*p =
      (((k/b)%p : ℕ) : ℤ) := by
    simpa only [Int.natCast_ediv] using hrem
  have hqNonneg : (0 : ℤ) ≤ (k : ℤ)/(b : ℤ) := by
    rw [← Int.natCast_ediv]
    exact Int.natCast_nonneg _
  have hq2Nonneg : (0 : ℤ) ≤ (k : ℤ)/(b : ℤ)/(p : ℤ) := by
    rw [← Int.natCast_ediv,← Int.natCast_ediv]
    exact Int.natCast_nonneg _
  have hmodWord := hbudget ((k/b)%p) (by
    have hm := Nat.mod_le (k/b) p
    unfold word
    omega)
  have hmodIntNonneg : (0 : ℤ) ≤ (k : ℤ)/(b : ℤ)%(p : ℤ) := by
    exact_mod_cast Nat.zero_le ((k/b)%p)
  have hmodIntWord : (k : ℤ)/(b : ℤ)%(p : ℤ) ≤ lim.word := by
    simpa only [Int.natCast_ediv,Int.natCast_emod] using hmodWord
  have htime1 : LightSmallDivide.time k b ≤ 20*(k+1)+20 := by
    unfold LightSmallDivide.time
    omega
  have htime2 : LightSmallDivide.time (k/b) p ≤ 20*(k+1)+20 := by
    unfold LightSmallDivide.time
    omega
  apply Meets.of_body hmain
  unfold body time
  (focus
    (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
    first | refine Ends.callToThen (LightSmallDivide.meets (d := d+1) (a := k) (b := b) hdivide μ hw1 _ (by omega)) ?_ ?_ ?_ ?_ | refine Ends.callToThen (LightSmallDivide.meets (d := d+1) (a := k) (b := b) hdivide μ hw1) ?_ ?_ ?_ ?_
    on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, LightSmallDivide.time] <;> first | omega | (ring_nf; omega)) | omega | (simp [LightSmallDivide.time] <;> first | omega | (ring_nf; omega)))
    on_goal -1 => omega
    on_goal -1 => (focus
                    try have := Std.space_le (by assumption)
                    try have := Std.const_le (by assumption)
                    simp [Limits.Addr, abs_le, -abs_mul, LightSmallDivide.time] <;> omega)
    on_goal -1 => (rintro q μ₁ ⟨hqval,hmem₁⟩ <;> try with_unfolding_none refine Ends.skip ?_))
  subst μ₁
  subst q
  (focus
    (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
    first | refine Ends.callToThen (LightSmallDivide.meets (d := d+1) (a := k/b) (b := p) hdivide μ hw2 _ (by omega)) ?_ ?_ ?_ ?_ | refine Ends.callToThen (LightSmallDivide.meets (d := d+1) (a := k/b) (b := p) hdivide μ hw2) ?_ ?_ ?_ ?_
    on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, LightSmallDivide.time] <;> first | omega | (ring_nf; omega)) | omega | (simp [LightSmallDivide.time] <;> first | omega | (ring_nf; omega)))
    on_goal -1 => omega
    on_goal -1 => (focus
                    try have := Std.space_le (by assumption)
                    try have := Std.const_le (by assumption)
                    simp [Limits.Addr, abs_le, -abs_mul, LightSmallDivide.time] <;> omega)
    on_goal -1 => (rintro q2 μ₂ ⟨hq2val,hmem₂⟩ <;> try with_unfolding_none refine Ends.skip ?_))
  subst μ₂
  subst q2
  (focus
    (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
    refine Ends.setToThen ((k/b)%p : ℕ) ?_ ?_ ?_
    on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hrem,hremInt,LightSmallDivide.time] <;> first | omega | (ring_nf; omega)) | omega | (simp [hrem,hremInt,LightSmallDivide.time] <;> first | omega | (ring_nf; omega)))
    on_goal -1 => (focus
                    try have := Std.space_le (by assumption)
                    try have := Std.const_le (by assumption)
                    simp [Limits.Addr, abs_le, -abs_mul, hrem,hremInt,LightSmallDivide.time] <;> omega)
    try with_unfolding_none refine Ends.skip ?_)
  exact ⟨rfl,rfl⟩

def program : Program := [body 1,LightSmallDivide.body]

theorem program_meets {k b p : ℕ} (μ : ℕ → ℤ)
    (hd : d < lim.depth) (hword : (word k b p : ℤ) ≤ lim.word) :
    Meets lim program 0 d [k,b,p] μ (time k)
      (fun r μ' => r = (((k/b)%p : ℕ) : ℤ) ∧ μ'=μ) :=
  meets rfl rfl μ hd hword

end ThreeSum.LightRadixDigit
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/


