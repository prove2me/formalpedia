-- Prove2me | Definitions.hex_83.hex_1b.Def_WSubmissionThreeSumLightTernaryWeightedSum
-- name    : WSubmissionThreeSumLightTernaryWeightedSum
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-14T08:26:37.842246+00:00
-- url     : https://prove2.me/theorems/831b9c7a-aa8a-5e11-a417-66826bc4c8b5
-- title:
--   W module Submission.ThreeSum.LightTernaryWeightedSum
-- statement:
--   Deterministic integer 3SUM in O(n^1.9202794081847461) word-RAM time: a single word-RAM program decides 3SUM on every instance, and for every kappa its running time is O(n^r) with r = 19202794081847461/10^16 on inputs of polynomial magnitude, for all sufficiently large word sizes. The internal threshold is 1920279408184742288378697551909589122/10^36, strictly below the stated rational. mvp593/math 3sum.
-- source:
--   mvp593/math 3sum/publish (Apache-2.0; Wang Jiong-han weighted cache, c0ldzy17/floration ternary construction, Wharton/Bojnal; benchmark Alman-Vassilevska Williams via Anthropic). Lean v4.33.1 native. Internal exponent 1920279408184742288378697551909589122/10^36; mission specialization at 19202794081847461/10^16 by norm_num.

import Definitions.hex_25.hex_c6.Def_WSubmissionThreeSumLightLookupSum
import Definitions.hex_6a.hex_7b.Def_WSubmissionThreeSumApspLangRegions
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

/-! # Actual signed indirect sum with ternary coordinate weights -/

namespace ThreeSum.LightTernaryWeightedSum

open Light Finset

def sum (weights keys : ℕ → ℕ) (f : ℕ → ℤ) (n : ℕ) : ℤ :=
  ∑ i ∈ range n, (weights i : ℤ) * f (keys i)

@[simp] theorem sum_zero (weights keys : ℕ → ℕ) (f : ℕ → ℤ) : sum weights keys f 0 = 0 := by
  simp [sum]

theorem sum_succ (weights keys : ℕ → ℕ) (f : ℕ → ℤ) (j : ℕ) :
    sum weights keys f (j+1) = sum weights keys f j + (weights j : ℤ)*f (keys j) :=
  sum_range_succ _ _

theorem sum_abs_le (weights keys : ℕ → ℕ) (f : ℕ → ℤ) {n j U : ℕ}
    (hw : ∀ i < n, weights i ≤ 2) (hf : ∀ i < n, |f (keys i)| ≤ U)
    (hj : j ≤ n) : |sum weights keys f j| ≤ 2*j*(U : ℤ) := by
  unfold sum
  calc
    |∑ i ∈ range j, (weights i : ℤ)*f (keys i)| ≤
        ∑ i ∈ range j, |(weights i : ℤ)*f (keys i)| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i ∈ range j, 2*(U : ℤ) := by
      apply Finset.sum_le_sum
      intro i hi
      have hin : i < n := (mem_range.mp hi).trans_le hj
      rw [abs_mul, abs_of_nonneg (Int.natCast_nonneg _)]
      exact mul_le_mul (by exact_mod_cast hw i hin) (hf i hin) (abs_nonneg _)
        (by norm_num)
    _ = _ := by simp; ring

def loopBody : Stmt :=
  .set 5 (v 5 +' M (v 0 +' v 6) *' M (v 2 +' M (v 1 +' v 6)))

def body : Stmt :=
  .set 5 (k 0) ;;
  .for 6 (v 3) loopBody ;;
  .set 0 (v 5)

def time (n : ℕ) : ℕ := 40*n+20

variable {lim : Limits} {P : Program} {d : ℕ}

theorem meets_on_keys {p ws ks table n pcount U : ℕ}
    (hmain : P[p]? = some body) (μ : ℕ → ℤ)
    (weights keys : ℕ → ℕ) (f : ℕ → ℤ)
    (hw : (lim.space : ℤ) ≤ lim.word)
    (hws : ws+n ≤ lim.space) (hks : ks+n ≤ lim.space)
    (htable : table+pcount ≤ lim.space)
    (hweights : ∀ i < n, μ (ws+i) = (weights i : ℤ))
    (hkeys : ∀ i < n, μ (ks+i) = (keys i : ℤ))
    (hrange : ∀ i < n, keys i < pcount)
    (hread : ∀ i < n, μ (table+keys i) = f (keys i))
    (hweight : ∀ i < n, weights i ≤ 2)
    (hvalue : ∀ i < n, |f (keys i)| ≤ U)
    (hword : 2*(n+1)*(U : ℤ)+3 ≤ lim.word) :
    Meets lim P p d [ws,ks,table,n,pcount] μ (time n)
      (fun r μ' => r = sum weights keys f n ∧ μ' = μ) := by
  have hf : ∀ i < n, |f (keys i)| ≤ U := hvalue
  apply Meets.of_body hmain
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
  refine Ends.pieceThen (Ends.for (T := 40*n+6)
    (Q := fun σ => σ = ⟨frame [ws,ks,table,n,pcount,sum weights keys f n,n],μ⟩)
    (fun j σ => σ = ⟨frame [ws,ks,table,n,pcount,sum weights keys f j,j],μ⟩)
    n 30 ?start ?round ?done ?bound (hT := by (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] <;> first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega))))) ?after
  case start => simp [sum_zero,update_frame_setLocal]
  case round =>
    rintro j _ hj _ rfl
    have hwr := hweights j hj
    have hkr := hkeys j hj
    have hkRange := hrange j hj
    have hr := hread j hj
    have hwrange := hweight j hj
    have hfrange := abs_le.mp (hf j hj)
    have hprod : |(weights j : ℤ)*f (keys j)| ≤ 2*(U : ℤ) := by
      rw [abs_mul,abs_of_nonneg (Int.natCast_nonneg _)]
      exact mul_le_mul (by exact_mod_cast hwrange) (hf j hj) (abs_nonneg _) (by norm_num)
    have hprodb := abs_le.mp hprod
    have hprodWord : 2*(U : ℤ) ≤ lim.word := by
      nlinarith [Int.natCast_nonneg n,Int.natCast_nonneg U]
    have hsum := abs_le.mp (sum_abs_le weights keys f hweight hf (j := j+1) (by omega))
    have hsum0 := abs_le.mp (sum_abs_le weights keys f hweight hf (j := j) (by omega))
    have hsumcast := sum_succ weights keys f j
    have hmul : 2*(j+1)*(U : ℤ) ≤ 2*(n+1)*(U : ℤ) := by gcongr
    have hmulcast : 2*((j+1 : ℕ) : ℤ)*(U : ℤ) ≤ 2*(n+1)*(U : ℤ) := by
      push_cast
      exact hmul
    have hsw : |sum weights keys f (j+1)| ≤ lim.word :=
      (sum_abs_le weights keys f hweight hf (j := j+1) (by omega)).trans
        (hmulcast.trans (by omega))
    have hswbounds := abs_le.mp hsw
    have hmul0 : 2*(j : ℤ)*(U : ℤ) ≤ 2*(n+1)*(U : ℤ) := by gcongr; omega
    have hsw0 : |sum weights keys f j| ≤ lim.word :=
      (sum_abs_le weights keys f hweight hf (j := j) (by omega)).trans
        (hmul0.trans (by omega))
    have hsw0bounds := abs_le.mp hsw0
    unfold loopBody
    refine Ends.setLast ?_ (hs := by (focus
                                       try have := Std.space_le (by assumption)
                                       try have := Std.const_le (by assumption)
                                       simp [Limits.Addr, abs_le, -abs_mul, hwr,hkr,hr,← hsumcast] <;> omega))
      (hT := by (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] <;> first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega))))
    simp [hwr,hkr,hr,← hsumcast,update_frame_setLocal]
  case done => intro σ hcounter hshape; exact hshape
  case bound => rintro j _ hj _ rfl; (focus
                                       try have := Std.space_le (by assumption)
                                       try have := Std.const_le (by assumption)
                                       simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
  case after =>
    intro σ hshape
    rw [hshape]
    (focus
      (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
      refine Ends.setToThen (sum weights keys f n) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] <;> first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => (focus
                      try have := Std.space_le (by assumption)
                      try have := Std.const_le (by assumption)
                      simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
    exact ⟨rfl,rfl⟩

def program : Program := [body]

end ThreeSum.LightTernaryWeightedSum
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/


