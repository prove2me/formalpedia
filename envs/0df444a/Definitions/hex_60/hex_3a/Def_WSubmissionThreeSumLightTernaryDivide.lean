-- Prove2me | Definitions.hex_60.hex_3a.Def_WSubmissionThreeSumLightTernaryDivide
-- name    : WSubmissionThreeSumLightTernaryDivide
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-14T07:25:22.953222+00:00
-- url     : https://prove2.me/theorems/603aabb3-8df5-58a8-b45e-551e5c44028f
-- title:
--   W module Submission.ThreeSum.LightTernaryDivide
-- statement:
--   Deterministic integer 3SUM in O(n^1.9202794081847461) word-RAM time: a single word-RAM program decides 3SUM on every instance, and for every kappa its running time is O(n^r) with r = 19202794081847461/10^16 on inputs of polynomial magnitude, for all sufficiently large word sizes. The internal threshold is 1920279408184742288378697551909589122/10^36, strictly below the stated rational. mvp593/math 3sum.
-- source:
--   mvp593/math 3sum/publish (Apache-2.0; Wang Jiong-han weighted cache, c0ldzy17/floration ternary construction, Wharton/Bojnal; benchmark Alman-Vassilevska Williams via Anthropic). Lean v4.33.1 native. Internal exponent 1920279408184742288378697551909589122/10^36; mission specialization at 19202794081847461/10^16 by norm_num.

import Definitions.hex_14.hex_2b.Def_WSubmissionThreeSumLightOutputDecodeDivide
import Mathlib.Data.Int.Order.Lemmas
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

/-! # Actual logarithmic signed exact division for homogeneous Euler recovery -/

namespace ThreeSum.LightTernaryDivide

open Light

variable {lim : Limits} {P : Program} {d : ℕ}

def body (pDivide : ℕ) : Stmt :=
  .ite (v 0 <' k 0)
    (.call pDivide [k 0 -' v 0,v 1,v 2] 3 ;;
      .set 0 (k 0 -' v 3))
    (.call pDivide [v 0,v 1,v 2] 0)

def time (V : ℕ) : ℕ := LightOutputDecodeDivide.budget V + 50

theorem meets {pMain pDivide Mo V fr : ℕ} {a q : ℤ}
    (hmain : P[pMain]? = some (body pDivide))
    (hdivide : P[pDivide]? = some LightOutputDecodeDivide.body)
    (μ : ℕ → ℤ) (F : Light.Emod.Pre lim Mo V fr)
    (ha : a.natAbs ≤ V) (heq : a = (Mo : ℤ) * q) (hd : d+1 ≤ lim.depth) :
    Meets lim P pMain d [a,Mo,fr] μ (time V)
      (fun r μ' => r = q ∧ Kept μ μ' fr) := by
  (obtain ⟨⟩ := id F)
  have hM : (0 : ℤ) < (Mo : ℤ) := by exact_mod_cast F.mod_pos
  have hn : (Mo : ℤ) ≠ 0 := ne_of_gt hM
  have habs : |a| ≤ (V : ℤ) := by
    rw [← Int.natCast_natAbs]
    exact_mod_cast ha
  apply Meets.of_body hmain
  unfold body time
  (focus
    (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
    refine Ends.iteIffThen (a < 0) (fun hneg => ?_) (fun hnonneg => ?_) ?_ ?_
    on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, LightOutputDecodeDivide.budget] <;> first | omega | (ring_nf; omega)) | omega | (simp [LightOutputDecodeDivide.budget] <;> first | omega | (ring_nf; omega)))
    on_goal -1 => (focus
                    try have := Std.space_le (by assumption)
                    try have := Std.const_le (by assumption)
                    simp [Limits.Addr, abs_le, -abs_mul, LightOutputDecodeDivide.budget] <;> omega)
    all_goals (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_))
  · have hna : ((-a).toNat : ℤ) = -a := Int.toNat_of_nonneg (by omega)
    have hnav : (-a).toNat ≤ V := by
      have hab : -a ≤ (V : ℤ) := by omega
      omega
    have hc := LightOutputDecodeDivide.bounded_meets (d := d+1)
      (a := (-a).toNat) (μ := μ) hdivide F hnav
    have hquot : (((-a).toNat / Mo : ℕ) : ℤ) = -q := by
      rw [Int.natCast_ediv, hna, heq]
      rw [show -((Mo : ℤ)*q) = (Mo : ℤ)*(-q) by ring,
        Int.mul_ediv_cancel_left _ hn]
    have hqabs : |q| ≤ |a| := by
      rw [heq, abs_mul]
      have hMp : 1 ≤ |(Mo : ℤ)| := by rw [abs_of_pos hM]; exact_mod_cast F.mod_pos
      nlinarith [abs_nonneg q]
    (focus
      (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
      first | refine Ends.callToThen (hc _ (by omega)) ?_ ?_ ?_ ?_ | refine Ends.callToThen (hc) ?_ ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hna,LightOutputDecodeDivide.budget] <;> first | omega | (ring_nf; omega)) | omega | (simp [hna,LightOutputDecodeDivide.budget] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => omega
      on_goal -1 => (focus
                      try have := Std.space_le (by assumption)
                      try have := Std.const_le (by assumption)
                      simp [Limits.Addr, abs_le, -abs_mul, hna,LightOutputDecodeDivide.budget] <;> omega)
      on_goal -1 => (rintro r μ' ⟨hr,hkeep⟩ <;> try with_unfolding_none refine Ends.skip ?_))
    have hrq : r = -q := hr.trans hquot
    have hqb := abs_le.mp (hqabs.trans habs)
    have hrb : |r| ≤ (V : ℤ) := by
      rw [hrq,abs_neg]
      exact hqabs.trans habs
    have hrbounds := abs_le.mp hrb
    (focus
      (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
      refine Ends.setToThen (q) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hrq,LightOutputDecodeDivide.budget] <;> first | omega | (ring_nf; omega)) | omega | (simp [hrq,LightOutputDecodeDivide.budget] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => (focus
                      try have := Std.space_le (by assumption)
                      try have := Std.const_le (by assumption)
                      simp [Limits.Addr, abs_le, -abs_mul, hrq,LightOutputDecodeDivide.budget] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
    exact ⟨rfl,hkeep⟩
  · have ha0 : 0 ≤ a := by omega
    have hpa : (a.toNat : ℤ) = a := Int.toNat_of_nonneg ha0
    have hpav : a.toNat ≤ V := by
      have hab : a ≤ (V : ℤ) := by omega
      omega
    have hc := LightOutputDecodeDivide.bounded_meets (d := d+1)
      (a := a.toNat) (μ := μ) hdivide F hpav
    have hquot : ((a.toNat / Mo : ℕ) : ℤ) = q := by
      rw [Int.natCast_ediv, hpa, heq, Int.mul_ediv_cancel_left _ hn]
    (focus
      (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
      first | refine Ends.callToThen (hc _ (by omega)) ?_ ?_ ?_ ?_ | refine Ends.callToThen (hc) ?_ ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hpa,LightOutputDecodeDivide.budget] <;> first | omega | (ring_nf; omega)) | omega | (simp [hpa,LightOutputDecodeDivide.budget] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => omega
      on_goal -1 => (focus
                      try have := Std.space_le (by assumption)
                      try have := Std.const_le (by assumption)
                      simp [Limits.Addr, abs_le, -abs_mul, hpa,LightOutputDecodeDivide.budget] <;> omega)
      on_goal -1 => (rintro r μ' ⟨hr,hkeep⟩ <;> try with_unfolding_none refine Ends.skip ?_))
    exact ⟨hr.trans hquot,hkeep⟩

def program : Program := [body 1,LightOutputDecodeDivide.body]

theorem time_bound (V : ℕ) : time V ≤ 200*(Nat.log 2 (V+1)+2) := by
  unfold time LightOutputDecodeDivide.budget
  omega

end ThreeSum.LightTernaryDivide
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/


