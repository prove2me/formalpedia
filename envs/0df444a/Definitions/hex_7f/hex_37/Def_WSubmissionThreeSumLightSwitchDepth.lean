-- Prove2me | Definitions.hex_7f.hex_37.Def_WSubmissionThreeSumLightSwitchDepth
-- name    : WSubmissionThreeSumLightSwitchDepth
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-14T18:33:17.087672+00:00
-- url     : https://prove2.me/theorems/7f37462c-3a95-59f2-a4aa-14349bfc935e
-- title:
--   W module Submission.ThreeSum.LightSwitchDepth
-- statement:
--   Deterministic integer 3SUM in O(n^1.9202794081847461) word-RAM time: a single word-RAM program decides 3SUM on every instance, and for every kappa its running time is O(n^r) with r = 19202794081847461/10^16 on inputs of polynomial magnitude, for all sufficiently large word sizes. The internal threshold is 1920279408184742288378697551909589122/10^36, strictly below the stated rational. mvp593/math 3sum.
-- source:
--   mvp593/math 3sum/publish (Apache-2.0; Wang Jiong-han weighted cache, c0ldzy17/floration ternary construction, Wharton/Bojnal; benchmark Alman-Vassilevska Williams via Anthropic). Lean v4.33.1 native. Internal exponent 1920279408184742288378697551909589122/10^36; mission specialization at 19202794081847461/10^16 by norm_num.

import Definitions.hex_13.hex_e5.Def_WSubmissionThreeSumLightSwitch
import Definitions.hex_f3.hex_58.Def_WSubmissionThreeSumLightSmallDivide
import Definitions.hex_ba.hex_ac.Def_WSubmissionThreeSumApspLangTactics
import Definitions.hex_85.hex_ef.Def_WSubmissionThreeSumApspLangRules
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

/-! # Actual computation of the terminal reporting depth -/

namespace ThreeSum.LightSwitchDepth

open Light

def depth (J : ℕ) : ℕ := 13*J/20

def body (pDiv : ℕ) : Stmt :=
  .call pDiv [k 13 *' v 0,k 20] 1 ;;
  .set 0 (v 1)

def time (J : ℕ) : ℕ := LightSmallDivide.time (13*J) 20+50
def word (J : ℕ) : ℕ := 13*J+22

variable {lim : Limits} {P : Program} {μ : ℕ→ℤ} {J d : ℕ}

theorem meets {p pDiv : ℕ} (hp : P[p]?=some (body pDiv))
    (hdiv : P[pDiv]?=some LightSmallDivide.body)
    (hword : (word J : ℤ) ≤ lim.word) (hd : d < lim.depth) :
    Meets lim P p d [J] μ (time J)
      (fun result ν => result=(depth J : ℤ) ∧ ν=μ) := by
  unfold word at hword
  apply Meets.of_body hp
  unfold body time
  have hc := LightSmallDivide.meets (d := d+1) (a := 13*J) (b := 20) hdiv μ hword
  (focus
    (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
    first | refine Ends.callToThen (hc _ (by omega)) ?_ ?_ ?_ ?_ | refine Ends.callToThen (hc) ?_ ?_ ?_ ?_
    on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, word,LightSmallDivide.time] <;> first | omega | (ring_nf; omega)) | omega | (simp [word,LightSmallDivide.time] <;> first | omega | (ring_nf; omega)))
    on_goal -1 => omega
    on_goal -1 => (focus
                    try have := Std.space_le (by assumption)
                    try have := Std.const_le (by assumption)
                    simp [Limits.Addr, abs_le, -abs_mul, word,LightSmallDivide.time] <;> omega)
    on_goal -1 => (rintro result ν ⟨hresult,rfl⟩ <;> try with_unfolding_none refine Ends.skip ?_))
  (focus
    (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
    refine Ends.setToThen (depth J) ?_ ?_ ?_
    on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, depth,word,LightSmallDivide.time,hresult] <;> first | omega | (ring_nf; omega)) | omega | (simp [depth,word,LightSmallDivide.time,hresult] <;> first | omega | (ring_nf; omega)))
    on_goal -1 => (focus
                    try have := Std.space_le (by assumption)
                    try have := Std.const_le (by assumption)
                    simp [Limits.Addr, abs_le, -abs_mul, depth,word,LightSmallDivide.time,hresult] <;> omega)
    try with_unfolding_none refine Ends.skip ?_)
  exact ⟨rfl,rfl⟩

def program : Program := [body 1,LightSmallDivide.body]

theorem program_meets (hword : (word J : ℤ) ≤ lim.word) (hd : d < lim.depth) :
    Meets lim program 0 d [J] μ (time J)
      (fun result ν => result=(depth J : ℤ) ∧ ν=μ) := meets rfl rfl hword hd

theorem depth_eq_terminalDepth (n : ℕ) :
    depth (Scales.blockCount (Scales.inputBits n))=Switch.terminalDepth n := rfl

theorem time_bound (J : ℕ) : time J ≤ 260*J+90 := by
  have hh := LightSmallDivide.time_bound (13*J) 20
  unfold time
  omega

end ThreeSum.LightSwitchDepth
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/


