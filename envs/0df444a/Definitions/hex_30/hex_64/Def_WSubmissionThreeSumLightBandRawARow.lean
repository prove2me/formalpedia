-- Prove2me | Definitions.hex_30.hex_64.Def_WSubmissionThreeSumLightBandRawARow
-- name    : WSubmissionThreeSumLightBandRawARow
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-14T16:45:37.383263+00:00
-- url     : https://prove2.me/theorems/306471c9-096d-5f50-b64a-1affcad8ccdd
-- title:
--   W module Submission.ThreeSum.LightBandRawARow
-- statement:
--   Deterministic integer 3SUM in O(n^1.9202794081847461) word-RAM time: a single word-RAM program decides 3SUM on every instance, and for every kappa its running time is O(n^r) with r = 19202794081847461/10^16 on inputs of polynomial magnitude, for all sufficiently large word sizes. The internal threshold is 1920279408184742288378697551909589122/10^36, strictly below the stated rational. mvp593/math 3sum.
-- source:
--   mvp593/math 3sum/publish (Apache-2.0; Wang Jiong-han weighted cache, c0ldzy17/floration ternary construction, Wharton/Bojnal; benchmark Alman-Vassilevska Williams via Anthropic). Lean v4.33.1 native. Internal exponent 1920279408184742288378697551909589122/10^36; mission specialization at 19202794081847461/10^16 by norm_num.

import Definitions.hex_f1.hex_bd.Def_WSubmissionThreeSumBandRawA
import Definitions.hex_e5.hex_c1.Def_WSubmissionThreeSumApspLangLibCopy
import Definitions.hex_6a.hex_7b.Def_WSubmissionThreeSumApspLangRegions
import Definitions.hex_ba.hex_ac.Def_WSubmissionThreeSumApspLangTactics
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

/-!
# One actual A-band incidence row

Values are copied from the retained sorted A segment. Parallel arrays
receive the physical owner slot and the sorted-array coordinate.
-/

namespace ThreeSum.LightBandRawARow

open Light

set_option maxHeartbeats 1400000
set_option maxRecDepth 7000

/-- Source, value output, owner output, position output, length, owner, start. -/
def body (pCopy pFill : ℕ) : Stmt :=
  .call pCopy [v 0,v 1,v 4] 7 ;;
  .call pFill [v 2,v 4,v 5] 7 ;;
  pass 8 (v 4) (v 3) (v 6 +' v 8)

def time (n : ℕ) : ℕ := copyTime n+fillTime n+30*n+100

def KeptOthers (μ ν : ℕ → ℤ) (values owners positions n : ℕ) : Prop :=
  SameOn (fun a => Outside values n a ∧ Outside owners n a ∧ Outside positions n a) μ ν

variable {lim : Limits} {P : Program} {d : ℕ} {μ : ℕ → ℤ}
    {src values owners positions n owner start : ℕ}

theorem meets {pMain pCopy pFill : ℕ}
    (hmain : P[pMain]?=some (body pCopy pFill))
    (hcopy : P[pCopy]?=some copyBody) (hfill : P[pFill]?=some fillBody)
    (hw : (lim.space : ℤ) ≤ lim.word) (hd : d < lim.depth)
    (hsrc : src+n ≤ values) (hvalues : values+n ≤ owners)
    (howners : owners+n ≤ positions) (hspace : positions+n ≤ lim.space)
    (hstart : start+n ≤ lim.space) :
    Meets lim P pMain d [src,values,owners,positions,n,owner,start] μ (time n)
      (fun _ ν =>
        (∀ j < n, ν (values+j)=μ (src+j) ∧
          ν (owners+j)=(owner : ℤ) ∧ ν (positions+j)=((start+j : ℕ) : ℤ)) ∧
        KeptOthers μ ν values owners positions n) := by
  apply Meets.of_body hmain
  unfold body time
  (focus
    (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
    first | refine Ends.callToThen (copy_meets (d := d+1) (μ := μ) (src := src) (dst := values) (n := n) hcopy hw (by omega) (by omega) (Or.inl hsrc) _ (by omega)) ?_ ?_ ?_ ?_ | refine Ends.callToThen (copy_meets (d := d+1) (μ := μ) (src := src) (dst := values) (n := n) hcopy hw (by omega) (by omega) (Or.inl hsrc)) ?_ ?_ ?_ ?_
    on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] <;> first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega)))
    on_goal -1 => omega
    on_goal -1 => (focus
                    try have := Std.space_le (by assumption)
                    try have := Std.const_le (by assumption)
                    simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
    on_goal -1 => (rintro unused ν₁ ⟨hcopied,hkeepCopy⟩ <;> try with_unfolding_none refine Ends.skip ?_))
  (focus
    (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
    first | refine Ends.callToThen (fill_meets (d := d+1) (μ := ν₁) (dst := owners) (n := n) (x := (owner : ℤ)) hfill hw (by omega) _ (by omega)) ?_ ?_ ?_ ?_ | refine Ends.callToThen (fill_meets (d := d+1) (μ := ν₁) (dst := owners) (n := n) (x := (owner : ℤ)) hfill hw (by omega)) ?_ ?_ ?_ ?_
    on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] <;> first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega)))
    on_goal -1 => omega
    on_goal -1 => (focus
                    try have := Std.space_le (by assumption)
                    try have := Std.const_le (by assumption)
                    simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
    on_goal -1 => (rintro unused ν₂ ⟨hfilled,hkeepFill⟩ <;> try with_unfolding_none refine Ends.skip ?_))
  refine Ends.pass (fun j => ((start+j : ℕ) : ℤ)) (fun j hj => ?_)
    ?_ hw hspace rfl rfl (hT := by (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, copyTime,fillTime] <;> first | omega | (ring_nf; omega)) | omega | (simp [copyTime,fillTime] <;> first | omega | (ring_nf; omega))))
  · (focus
      try have := Std.space_le (by assumption)
      try have := Std.const_le (by assumption)
      simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
  · dsimp only
    constructor
    · intro j hj
      constructor
      · rw [wrote_rest (by omega),hkeepFill _ (Or.inl (by omega))]
        exact hcopied j hj
      · constructor
        · rw [wrote_rest (by omega)]
          exact (hfilled j (by simpa using hj)).trans (List.getElem_replicate ..)
        · exact wrote_done hj
    · intro a ha
      rw [wrote_rest ha.2.2,hkeepFill a ha.2.1,hkeepCopy a ha.1]

def program : Program := [body 1 2,copyBody,fillBody]

end ThreeSum.LightBandRawARow
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/


