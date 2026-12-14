-- Prove2me | Definitions.hex_74.hex_76.Def_WSubmissionThreeSumLightTernaryRepeatWord
-- name    : WSubmissionThreeSumLightTernaryRepeatWord
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-14T15:30:40.439406+00:00
-- url     : https://prove2.me/theorems/747660c4-0705-55d8-9c5e-ffcece833435
-- title:
--   W module Submission.ThreeSum.LightTernaryRepeatWord
-- statement:
--   Deterministic integer 3SUM in O(n^1.9202794081847461) word-RAM time: a single word-RAM program decides 3SUM on every instance, and for every kappa its running time is O(n^r) with r = 19202794081847461/10^16 on inputs of polynomial magnitude, for all sufficiently large word sizes. The internal threshold is 1920279408184742288378697551909589122/10^36, strictly below the stated rational. mvp593/math 3sum.
-- source:
--   mvp593/math 3sum/publish (Apache-2.0; Wang Jiong-han weighted cache, c0ldzy17/floration ternary construction, Wharton/Bojnal; benchmark Alman-Vassilevska Williams via Anthropic). Lean v4.33.1 native. Internal exponent 1920279408184742288378697551909589122/10^36; mission specialization at 19202794081847461/10^16 by norm_num.

import Definitions.hex_df.hex_5a.Def_WSubmissionThreeSumLightNatPower
import Definitions.hex_6f.hex_6c.Def_WSubmissionThreeSumApspLangCalls
import Definitions.hex_ba.hex_ac.Def_WSubmissionThreeSumApspLangTactics
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

namespace ThreeSum.LightTernaryRepeatWord
open Light
set_option maxHeartbeats 2000000

def value (q b : ℕ) : ℕ→ ℕ
  | 0=>0
  | i+1=>value q b i*b+q

def body : Stmt :=
  .set 3 (k 0) ;;
  .for 4 (v 2) (.set 3 (v 3 *' v 1 +' v 0)) ;;
  .set 0 (v 3)

def time (s : ℕ) : ℕ := 30*s+30

theorem meets {lim : Limits} {P : Program} {d p q b s : ℕ}
    (hp : P[p]?=some body) (μ : ℕ→ ℤ)
    (hq : (q:ℤ)≤ lim.word) (hb : (b:ℤ)≤ lim.word) (hs : (s:ℤ)≤ lim.word)
    (hfit : ∀ i≤ s, (value q b i:ℤ)≤ lim.word) :
    Meets lim P p d [q,b,s] μ (time s) (fun r ν=>r=(value q b s:ℤ) ∧ ν=μ) := by
  have h0 : (0:ℤ)≤ lim.word := by omega
  apply Meets.of_body hp
  unfold body time
  (focus
    (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
    refine Ends.setToThen (0:ℕ) ?_ ?_ ?_
    on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] <;> first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega)))
    on_goal -1 => (focus
                    try have := Std.space_le (by assumption)
                    try have := Std.const_le (by assumption)
                    simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
    try with_unfolding_none refine Ends.skip ?_)
  refine Ends.pieceThen (Ends.for (T:= 25*s+10)
    (Q:= fun σ=>σ=⟨frame [q,b,s,(value q b s:ℕ),s],μ⟩)
    (fun i σ=>σ=⟨frame [q,b,s,(value q b i:ℕ),i],μ⟩) s 7
    ?start ?round ?done ?bound) ?after (hT:= by (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] <;> first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega))))
  case start =>simp [update_frame_setLocal,value]
  case round =>
    rintro i σ hi hc rfl
    have hnext:= hfit (i+1) (by omega)
    have he : (value q b (i+1):ℤ)=(value q b i:ℤ)*(b:ℤ)+(q:ℤ) :=by simp [value]
    have hprod : (value q b i:ℤ)*(b:ℤ)≤lim.word :=by omega
    have hprod0 : (0:ℤ)≤ (value q b i:ℤ)*(b:ℤ) := by positivity
    refine Ends.setLast ?_ (hs:= by (focus
                                      try have := Std.space_le (by assumption)
                                      try have := Std.const_le (by assumption)
                                      simp [Limits.Addr, abs_le, -abs_mul, value] <;> omega)) (hT:= by (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] <;> first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega))))
    simp [update_frame_setLocal,value]
  case done =>intro σ _ hI; exact hI
  case bound =>rintro i σ hi hc rfl; (focus
                                       try have := Std.space_le (by assumption)
                                       try have := Std.const_le (by assumption)
                                       simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
  case after =>
    rintro σ rfl
    have hv:= hfit s le_rfl
    (focus
      (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
      refine Ends.setToThen (value q b s:ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] <;> first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => (focus
                      try have := Std.space_le (by assumption)
                      try have := Std.const_le (by assumption)
                      simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
    exact ⟨rfl,rfl⟩

end ThreeSum.LightTernaryRepeatWord
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/


