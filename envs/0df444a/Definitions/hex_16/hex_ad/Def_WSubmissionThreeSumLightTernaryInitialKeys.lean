-- Prove2me | Definitions.hex_16.hex_ad.Def_WSubmissionThreeSumLightTernaryInitialKeys
-- name    : WSubmissionThreeSumLightTernaryInitialKeys
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-14T15:29:58.804812+00:00
-- url     : https://prove2.me/theorems/16ad1bfe-095c-58f3-839f-dc598dc48db9
-- title:
--   W module Submission.ThreeSum.LightTernaryInitialKeys
-- statement:
--   Deterministic integer 3SUM in O(n^1.9202794081847461) word-RAM time: a single word-RAM program decides 3SUM on every instance, and for every kappa its running time is O(n^r) with r = 19202794081847461/10^16 on inputs of polynomial magnitude, for all sufficiently large word sizes. The internal threshold is 1920279408184742288378697551909589122/10^36, strictly below the stated rational. mvp593/math 3sum.
-- source:
--   mvp593/math 3sum/publish (Apache-2.0; Wang Jiong-han weighted cache, c0ldzy17/floration ternary construction, Wharton/Bojnal; benchmark Alman-Vassilevska Williams via Anthropic). Lean v4.33.1 native. Internal exponent 1920279408184742288378697551909589122/10^36; mission specialization at 19202794081847461/10^16 by norm_num.

import Definitions.hex_fe.hex_42.Def_WSubmissionThreeSumLightArray
import Definitions.hex_e5.hex_c1.Def_WSubmissionThreeSumApspLangLibCopy
import Definitions.hex_8d.hex_b2.Def_WSubmissionThreeSumApspLangLibSeg
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

namespace ThreeSum.LightTernaryInitialKeys
open Light
set_option maxHeartbeats 2000000

def body : Stmt :=
  .call 0 [v 0,v 1,k 0] 6 ;;
  .call 0 [v 2,v 3,k 0] 6 ;;
  .call 0 [v 4,v 5,k 0] 6 ;;
  .set 0 (k 0)

def program : Program :=[fillBody,body]
def time (nB nC nO : ℕ) : ℕ :=fillTime nB+fillTime nC+fillTime nO+100

/-- The empty-prefix original keys are constructed by real zero fills. -/
theorem program_meets {lim : Limits} {B nB C nC O nO d : ℕ} (μ : ℕ → ℤ)
    (hw : (lim.space : ℤ)≤lim.word) (hBC : B+nB≤C) (hCO : C+nC≤O)
    (hO : O+nO≤lim.space) (hd : d<lim.depth) :
    Meets lim program 1 d [B,nB,C,nC,O,nO] μ (time nB nC nO)
      (fun r ν => r=0 ∧ Kept μ ν B ∧
        (∀ i<nB, ν (B+i)=0) ∧ (∀ i<nC, ν (C+i)=0) ∧ (∀ i<nO, ν (O+i)=0)) := by
  have hBspace : B+nB≤lim.space := by omega
  have hCspace : C+nC≤lim.space := by omega
  have h0 := fill_meets (P := program) (μ := μ) (p := 0) (d := d+1) (dst := B) (n := nB) (x := (0 : ℤ)) rfl hw hBspace
  apply Meets.of_body (by rfl)
  unfold body time
  (focus
    (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
    first | refine Ends.callToThen (h0 _ (by omega)) ?_ ?_ ?_ ?_ | refine Ends.callToThen (h0) ?_ ?_ ?_ ?_
    on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] <;> first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega)))
    on_goal -1 => omega
    on_goal -1 => (focus
                    try have := Std.space_le (by assumption)
                    try have := Std.const_le (by assumption)
                    simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
    on_goal -1 => (rintro rb μb ⟨hb,kb⟩ <;> try with_unfolding_none refine Ends.skip ?_))
  have h1 := fill_meets (P := program) (μ := μb) (p := 0) (d := d+1) (dst := C) (n := nC) (x := (0 : ℤ)) rfl hw hCspace
  (focus
    (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
    first | refine Ends.callToThen (h1 _ (by omega)) ?_ ?_ ?_ ?_ | refine Ends.callToThen (h1) ?_ ?_ ?_ ?_
    on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] <;> first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega)))
    on_goal -1 => omega
    on_goal -1 => (focus
                    try have := Std.space_le (by assumption)
                    try have := Std.const_le (by assumption)
                    simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
    on_goal -1 => (rintro rc μc ⟨hc,kc⟩ <;> try with_unfolding_none refine Ends.skip ?_))
  have h2 := fill_meets (P := program) (μ := μc) (p := 0) (d := d+1) (dst := O) (n := nO) (x := (0 : ℤ)) rfl hw hO
  (focus
    (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
    first | refine Ends.callToThen (h2 _ (by omega)) ?_ ?_ ?_ ?_ | refine Ends.callToThen (h2) ?_ ?_ ?_ ?_
    on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] <;> first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega)))
    on_goal -1 => omega
    on_goal -1 => (focus
                    try have := Std.space_le (by assumption)
                    try have := Std.const_le (by assumption)
                    simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
    on_goal -1 => (rintro ro ν ⟨ho,ko⟩ <;> try with_unfolding_none refine Ends.skip ?_))
  (focus
    (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
    refine Ends.setToThen (0 : ℕ) ?_ ?_ ?_
    on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] <;> first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega)))
    on_goal -1 => (focus
                    try have := Std.space_le (by assumption)
                    try have := Std.const_le (by assumption)
                    simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
    try with_unfolding_none refine Ends.skip ?_)
  refine ⟨by simp,?_,?_,?_,?_⟩
  · intro x hx
    change ν x=μ x
    rw [ko x (by omega),kc x (by omega),kb x (by omega)]
  · intro i hi
    change ν (B+i)=0
    rw [ko _ (by omega),kc _ (by omega)]
    exact (hb i (by simpa using hi)).trans (List.getElem_replicate _)
  · intro i hi
    change ν (C+i)=0
    rw [ko _ (by omega)]
    exact (hc i (by simpa using hi)).trans (List.getElem_replicate _)
  · intro i hi
    exact (ho i (by simpa using hi)).trans (List.getElem_replicate _)

theorem time_eq (nB nC nO : ℕ) : time nB nC nO=13*(nB+nC+nO)+118 := by
  simp [time,fillTime]
  omega

end ThreeSum.LightTernaryInitialKeys
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/


