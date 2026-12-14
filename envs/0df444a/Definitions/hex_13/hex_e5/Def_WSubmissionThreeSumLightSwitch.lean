-- Prove2me | Definitions.hex_13.hex_e5.Def_WSubmissionThreeSumLightSwitch
-- name    : WSubmissionThreeSumLightSwitch
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-14T18:32:50.754355+00:00
-- url     : https://prove2.me/theorems/13e58d31-76a3-5d66-8de8-b20550c2d118
-- title:
--   W module Submission.ThreeSum.LightSwitch
-- statement:
--   Deterministic integer 3SUM in O(n^1.9202794081847461) word-RAM time: a single word-RAM program decides 3SUM on every instance, and for every kappa its running time is O(n^r) with r = 19202794081847461/10^16 on inputs of polynomial magnitude, for all sufficiently large word sizes. The internal threshold is 1920279408184742288378697551909589122/10^36, strictly below the stated rational. mvp593/math 3sum.
-- source:
--   mvp593/math 3sum/publish (Apache-2.0; Wang Jiong-han weighted cache, c0ldzy17/floration ternary construction, Wharton/Bojnal; benchmark Alman-Vassilevska Williams via Anthropic). Lean v4.33.1 native. Internal exponent 1920279408184742288378697551909589122/10^36; mission specialization at 19202794081847461/10^16 by norm_num.

import Definitions.hex_24.hex_88.Def_WSubmissionThreeSumLightSwitchBounds
import Definitions.hex_cc.hex_5c.Def_WSubmissionThreeSumLightSwitchScalar
import Definitions.hex_ba.hex_ac.Def_WSubmissionThreeSumApspLangTactics
import Definitions.hex_85.hex_ef.Def_WSubmissionThreeSumApspLangRules
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

/-!
# Execute the exact cubic switch in the benchmark language

The fixed procedure increases q from zero until the first accepted integer.
At every prescribed reporting depth that integer exists, including when
the residual is zero. Memory is unchanged and all scalar intermediates fit
the explicit polynomial word bound.
-/

namespace ThreeSum.LightSwitch

open Light

set_option maxHeartbeats 1800000
set_option maxRecDepth 8000

def test : Cond :=
  (k 10 *' (v 0 -' v 1) *'
    (v 3 *' (k 799 *' v 2 *' v 2 +' v 3 *' (k 72 *' v 2 +' k 24 *' v 3)))) <'
    ((k 291 *' v 0 +' k 1000 *' v 1) *' v 2 *' v 2 *' v 2)

def body : Stmt :=
  .set 3 (k 0) ;;
  .while test (.set 3 (v 3 +' k 1)) ;;
  .set 0 (v 3)

def time (r : ℕ) : ℕ := 100*(r+1)+50

variable {lim : Limits} {P : Program} {μ : ℕ→ℤ} {J j r q d : ℕ}

theorem frame_vars_bound (hj : j ≤ J) (hq : q ≤ r) :
    ∀ i, |(frame [(J : ℤ),j,r,q]) i| ≤ ((J+r+1001 : ℕ) : ℤ) := by
  intro i
  rcases i with _ | _ | _ | _ | i <;> simp [frame] <;> omega

theorem test_safe (hj : j ≤ J) (hq : q ≤ r)
    (hword : (word J r : ℤ) ≤ lim.word) :
    test.Safe lim ⟨frame [(J : ℤ),j,r,q],μ⟩ := by
  have hv := frame_vars_bound hj hq
  have hB : 2 ≤ J+r+1001 := by omega
  unfold test Cond.Safe
  constructor
  · apply LightSwitchScalar.scalar_safe hB _ hv
      _ (by simp [LightSwitchScalar.Small])
    exact (Int.ofNat_le.mpr (Nat.pow_le_pow_right (by omega)
      (by decide : (k 10 *' (v 0 -' v 1) *'
        (v 3 *' (k 799 *' v 2 *' v 2 +' v 3 *' (k 72 *' v 2 +' k 24 *' v 3)))).cost ≤ 64))).trans hword
  · apply LightSwitchScalar.scalar_safe hB _ hv
      _ (by simp [LightSwitchScalar.Small])
    exact (Int.ofNat_le.mpr (Nat.pow_le_pow_right (by omega)
      (by decide : ((k 291 *' v 0 +' k 1000 *' v 1) *' v 2 *' v 2 *' v 2).cost ≤ 64))).trans hword

theorem test_holds_iff (hj : j ≤ J) :
    test.Holds ⟨frame [(J : ℤ),j,r,q],μ⟩ ↔ factor J j*cubic r q < left J j r := by
  simp only [test,Cond.Holds,Expr.val,Op.eval,frame,List.getD_cons_zero,
    List.getD_cons_succ,Nat.cast_add,Nat.cast_ofNat]
  unfold factor cubic left
  exact_mod_cast (Iff.rfl :
    10*(J-j)*(q*(799*r*r+q*(72*r+24*q))) < (291*J+1000*j)*r*r*r ↔
    10*(J-j)*(q*(799*r*r+q*(72*r+24*q))) < (291*J+1000*j)*r*r*r)

theorem meets {p : ℕ} (hp : P[p]?=some body) (hj : j ≤ J)
    (hne : (Switch.candidates J j r).Nonempty)
    (hword : (word J r : ℤ) ≤ lim.word) :
    Meets lim P p d [J,j,r] μ (time r)
      (fun result ν => result=(Switch.switchIndex J j r : ℤ) ∧ ν=μ) := by
  have hindex := index_le_residual hne
  have hbase : J+r+1001 ≤ word J r :=
    Nat.le_self_pow (by decide : (64 : ℕ) ≠ 0) _
  have hlinear : ((J+r+1001 : ℕ) : ℤ) ≤ lim.word :=
    (Int.ofNat_le.mpr hbase).trans hword
  apply Meets.of_body hp
  unfold body time
  (focus
    (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
    refine Ends.setToThen (0 : ℕ) ?_ ?_ ?_
    on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] <;> first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega)))
    on_goal -1 => (focus
                    try have := Std.space_le (by assumption)
                    try have := Std.const_le (by assumption)
                    simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
    try with_unfolding_none refine Ends.skip ?_)
  refine Ends.next (50*Switch.switchIndex J j r+60) (Ends.whileBlock
    (fun i σ => σ=⟨frame [(J : ℤ),j,r,i],μ⟩)
    (Switch.switchIndex J j r) (by simp) ?round ?done (by (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, test] <;> first | omega | (ring_nf; omega)) | omega | (simp [test] <;> first | omega | (ring_nf; omega)))))
    (hT := by (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, test] <;> first | omega | (ring_nf; omega)) | omega | (simp [test] <;> first | omega | (ring_nf; omega))))
  case round =>
    rintro i _ hi rfl
    have hle : i ≤ r := by omega
    refine ⟨test_safe hj hle hword,
      (test_holds_iff hj).mpr (before_rejects hne hi),by (focus
                                                           try have := Std.space_le (by assumption)
                                                           try have := Std.const_le (by assumption)
                                                           simp [Limits.Addr, abs_le, -abs_mul] <;> omega),?_⟩
    simp [update_frame_setLocal]
  case done =>
    rintro _ rfl
    refine ⟨test_safe hj hindex hword,?_,?_⟩
    · rw [test_holds_iff hj]
      exact not_lt_of_ge (at_accepts hne)
    · (focus
      (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
      refine Ends.setToThen (Switch.switchIndex J j r) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] <;> first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => (focus
                      try have := Std.space_le (by assumption)
                      try have := Std.const_le (by assumption)
                      simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
      exact ⟨rfl,rfl⟩

def program : Program := [body]

theorem program_meets (hj : j ≤ J) (hne : (Switch.candidates J j r).Nonempty)
    (hword : (word J r : ℤ) ≤ lim.word) :
    Meets lim program 0 d [J,j,r] μ (time r)
      (fun result ν => result=(Switch.switchIndex J j r : ℤ) ∧ ν=μ) :=
  meets rfl hj hne hword

theorem actual_meets {n j : ℕ} (hj : j ≤ Switch.terminalDepth n)
    (hword : (word (Scales.blockCount (Scales.inputBits n))
      (Switch.residualSize n j) : ℤ) ≤ lim.word) :
    Meets lim program 0 d
      [Scales.blockCount (Scales.inputBits n),j,Switch.residualSize n j] μ
      (time (Switch.residualSize n j))
      (fun result ν => result=(Switch.actualSwitch n j : ℤ) ∧ ν=μ) := by
  have hdepth := Switch.actual_depth_condition hj
  exact program_meets (by omega) (actual_candidates_nonempty hj) hword

end ThreeSum.LightSwitch
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/


