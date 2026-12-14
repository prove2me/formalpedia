-- Prove2me | Definitions.hex_08.hex_cd.Def_WSubmissionThreeSumLightSign
-- name    : WSubmissionThreeSumLightSign
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-14T14:37:57.930362+00:00
-- url     : https://prove2.me/theorems/08cdedf7-bd18-51af-b479-a0b4dce9315c
-- title:
--   W module Submission.ThreeSum.LightSign
-- statement:
--   Deterministic integer 3SUM in O(n^1.9202794081847461) word-RAM time: a single word-RAM program decides 3SUM on every instance, and for every kappa its running time is O(n^r) with r = 19202794081847461/10^16 on inputs of polynomial magnitude, for all sufficiently large word sizes. The internal threshold is 1920279408184742288378697551909589122/10^36, strictly below the stated rational. mvp593/math 3sum.
-- source:
--   mvp593/math 3sum/publish (Apache-2.0; Wang Jiong-han weighted cache, c0ldzy17/floration ternary construction, Wharton/Bojnal; benchmark Alman-Vassilevska Williams via Anthropic). Lean v4.33.1 native. Internal exponent 1920279408184742288378697551909589122/10^36; mission specialization at 19202794081847461/10^16 by norm_num.

import Definitions.hex_fe.hex_42.Def_WSubmissionThreeSumLightArray
import Definitions.hex_e5.hex_c1.Def_WSubmissionThreeSumApspLangLibCopy
import Definitions.hex_8d.hex_b2.Def_WSubmissionThreeSumApspLangLibSeg
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

/-! # Exact alternating signs by a bounded coordinate-count loop -/

namespace ThreeSum.LightSign

open Light

variable {lim : Limits} {P : Program}

/-- Arguments: signed value and a nonnegative exponent. -/
def body : Stmt := .for 2 (v 1) (.set 0 (k 0 -' v 0))

def time (e : ℕ) : ℕ := 20*e+20

def Inv (μ : ℕ → ℤ) (x : ℤ) (e j : ℕ) (σ : State) : Prop :=
  σ = ⟨frame [(-1 : ℤ)^j*x,e,j],μ⟩

theorem meets {pMain e d : ℕ} {x : ℤ} {μ : ℕ → ℤ}
    (hmain : P[pMain]? = some body)
    (hw : (lim.space : ℤ) ≤ lim.word) (he : e ≤ lim.space)
    (hvalue : |x| ≤ lim.word) :
    Meets lim P pMain d [x,e] μ (time e)
      (fun r μ' => r = (-1 : ℤ)^e*x ∧ μ' = μ) := by
  have hb (j : ℕ) : |(-1 : ℤ)^j*x| ≤ lim.word := by
    simpa only [abs_mul,abs_neg_one_pow,one_mul] using hvalue
  apply Meets.of_body hmain
  unfold body time
  refine Ends.for (Inv μ x e) e 10 ?start ?round ?done ?bound (hT := by (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] <;> first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega))))
  case start =>
    simp [Inv,update_frame_setLocal]
  case round =>
    rintro j _ hj _ rfl
    have hnext := abs_le.mp (hb (j+1))
    have htoggle : (0 : ℤ)-((-1 : ℤ)^j*x) = (-1 : ℤ)^(j+1)*x := by
      rw [pow_succ]
      ring
    (focus
      (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
      refine Ends.setToThen ((-1 : ℤ)^(j+1)*x) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, htoggle] <;> first | omega | (ring_nf; omega)) | omega | (simp [htoggle] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => (focus
                      try have := Std.space_le (by assumption)
                      try have := Std.const_le (by assumption)
                      simp [Limits.Addr, abs_le, -abs_mul, htoggle] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
    constructor
    · simp
    · simp [Inv,update_frame_setLocal]
  case done =>
    rintro _ _ rfl
    exact ⟨by simp,rfl⟩
  case bound =>
    rintro j _ hj _ rfl
    (focus
      try have := Std.space_le (by assumption)
      try have := Std.const_le (by assumption)
      simp [Limits.Addr, abs_le, -abs_mul] <;> omega)

def program : Program := [body]

theorem program_meets {e d : ℕ} {x : ℤ} {μ : ℕ → ℤ}
    (hw : (lim.space : ℤ) ≤ lim.word) (he : e ≤ lim.space)
    (hvalue : |x| ≤ lim.word) :
    Meets lim program 0 d [x,e] μ (time e)
      (fun r μ' => r = (-1 : ℤ)^e*x ∧ μ' = μ) :=
  meets rfl hw he hvalue

end ThreeSum.LightSign
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/


