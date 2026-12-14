-- Prove2me | Definitions.hex_24.hex_72.Def_WSubmissionThreeSumLightTernaryCommitKeys
-- name    : WSubmissionThreeSumLightTernaryCommitKeys
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-14T15:30:13.112259+00:00
-- url     : https://prove2.me/theorems/2472188f-647e-5aca-b7ed-fc09ec3f9c86
-- title:
--   W module Submission.ThreeSum.LightTernaryCommitKeys
-- statement:
--   Deterministic integer 3SUM in O(n^1.9202794081847461) word-RAM time: a single word-RAM program decides 3SUM on every instance, and for every kappa its running time is O(n^r) with r = 19202794081847461/10^16 on inputs of polynomial magnitude, for all sufficiently large word sizes. The internal threshold is 1920279408184742288378697551909589122/10^36, strictly below the stated rational. mvp593/math 3sum.
-- source:
--   mvp593/math 3sum/publish (Apache-2.0; Wang Jiong-han weighted cache, c0ldzy17/floration ternary construction, Wharton/Bojnal; benchmark Alman-Vassilevska Williams via Anthropic). Lean v4.33.1 native. Internal exponent 1920279408184742288378697551909589122/10^36; mission specialization at 19202794081847461/10^16 by norm_num.

import Definitions.hex_fe.hex_42.Def_WSubmissionThreeSumLightArray
import Definitions.hex_e5.hex_c1.Def_WSubmissionThreeSumApspLangLibCopy
import Definitions.hex_8d.hex_b2.Def_WSubmissionThreeSumApspLangLibSeg
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

namespace ThreeSum.LightTernaryCommitKeys
open Light
set_option maxHeartbeats 2000000

def body : Stmt :=
  .call 0 [v 0,v 1,v 2] 9 ;;
  .call 0 [v 3,v 4,v 5] 9 ;;
  .call 0 [v 6,v 7,v 8] 9 ;;
  .set 0 (k 0)

def program : Program :=[copyBody,body]
def time (nB nC nO : ℕ) : ℕ :=copyTime nB+copyTime nC+copyTime nO+100

/-- Copy the selected candidate's actual packed keys into the three retained
old-prefix buffers. All three source arrays are above the retained buffers,
so committing one side cannot change another side's source. -/
theorem program_meets {lim : Limits} {Bnew Bold nB Cnew Cold nC Onew Oold nO d : ℕ}
    (μ : ℕ → ℤ) (hw : (lim.space : ℤ)≤lim.word)
    (hBC : Bold+nB≤Cold) (hCO : Cold+nC≤Oold)
    (hOB : Oold+nO≤Bnew) (hOC : Oold+nO≤Cnew) (hOO : Oold+nO≤Onew)
    (hB : Bnew+nB≤lim.space) (hC : Cnew+nC≤lim.space) (hO : Onew+nO≤lim.space)
    (hd : d<lim.depth) :
    Meets lim program 1 d [Bnew,Bold,nB,Cnew,Cold,nC,Onew,Oold,nO] μ (time nB nC nO)
      (fun r ν => r=0 ∧ Kept μ ν Bold ∧
        (∀ i<nB, ν (Bold+i)=μ (Bnew+i)) ∧
        (∀ i<nC, ν (Cold+i)=μ (Cnew+i)) ∧
        (∀ i<nO, ν (Oold+i)=μ (Onew+i)) ∧
        (∀ x, Oold+nO≤x → ν x=μ x)) := by
  have hBold : Bold+nB≤lim.space := by omega
  have hCold : Cold+nC≤lim.space := by omega
  have hOold : Oold+nO≤lim.space := by omega
  have h0 := copy_meets (P := program) (μ := μ) (p := 0) (d := d+1)
    (src := Bnew) (dst := Bold) (n := nB) rfl hw hB hBold (Or.inr (by omega))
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
  have h1 := copy_meets (P := program) (μ := μb) (p := 0) (d := d+1)
    (src := Cnew) (dst := Cold) (n := nC) rfl hw hC hCold (Or.inr (by omega))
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
  have h2 := copy_meets (P := program) (μ := μc) (p := 0) (d := d+1)
    (src := Onew) (dst := Oold) (n := nO) rfl hw hO hOold (Or.inr (by omega))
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
  refine ⟨by simp,?_,?_,?_,?_,?_⟩
  · intro x hx
    change ν x=μ x
    rw [ko x (by omega),kc x (by omega),kb x (by omega)]
  · intro i hi
    change ν (Bold+i)=μ (Bnew+i)
    rw [ko _ (by omega),kc _ (by omega),hb i hi]
  · intro i hi
    change ν (Cold+i)=μ (Cnew+i)
    rw [ko _ (by omega),hc i hi,kb _ (by omega)]
  · intro i hi
    change ν (Oold+i)=μ (Onew+i)
    rw [ho i hi,kc _ (by omega),kb _ (by omega)]
  · intro x hx
    change ν x=μ x
    rw [ko x (by omega),kc x (by omega),kb x (by omega)]

theorem time_eq (nB nC nO : ℕ) : time nB nC nO=16*(nB+nC+nO)+118 := by
  simp [time,copyTime]
  omega

end ThreeSum.LightTernaryCommitKeys
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/


