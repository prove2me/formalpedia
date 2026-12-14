-- Prove2me | Definitions.hex_3a.hex_2d.Def_WSubmissionThreeSumLightReportingGatherPair
-- name    : WSubmissionThreeSumLightReportingGatherPair
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-14T18:17:31.290154+00:00
-- url     : https://prove2.me/theorems/3a2df397-4312-5b49-a1d0-0a4594d165d8
-- title:
--   W module Submission.ThreeSum.LightReportingGatherPair
-- statement:
--   Deterministic integer 3SUM in O(n^1.9202794081847461) word-RAM time: a single word-RAM program decides 3SUM on every instance, and for every kappa its running time is O(n^r) with r = 19202794081847461/10^16 on inputs of polynomial magnitude, for all sufficiently large word sizes. The internal threshold is 1920279408184742288378697551909589122/10^36, strictly below the stated rational. mvp593/math 3sum.
-- source:
--   mvp593/math 3sum/publish (Apache-2.0; Wang Jiong-han weighted cache, c0ldzy17/floration ternary construction, Wharton/Bojnal; benchmark Alman-Vassilevska Williams via Anthropic). Lean v4.33.1 native. Internal exponent 1920279408184742288378697551909589122/10^36; mission specialization at 19202794081847461/10^16 by norm_num.

import Definitions.hex_da.hex_0c.Def_WSubmissionThreeSumLightReportingGather
import Definitions.hex_6a.hex_7b.Def_WSubmissionThreeSumApspLangRegions
import Definitions.hex_ba.hex_ac.Def_WSubmissionThreeSumApspLangTactics
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

/-! # Actual aligned gathering of both selected reporting-prefix mask arrays -/

namespace ThreeSum.LightReportingGatherPair

open Light

variable {lim : Limits}

def body (pGather : ℕ) : Stmt :=
  .call pGather [v 0,v 1,v 5,v 3,v 4] 7 ;;
  .call pGather [v 0,v 2,v 6,v 3,v 4] 0

def program : Program := LightReportingGather.program ++ [body 0]
def time (t : ℕ) : ℕ := 2*LightReportingGather.time t+60

theorem program_meets {μ : ℕ → ℤ} {indices srcL srcR dstL dstR t n d : ℕ}
    (index : ℕ → ℕ) (left right : ℕ → ℤ)
    (hw : (lim.space : ℤ) ≤ lim.word)
    (hindices : indices+t ≤ lim.space) (hsrcL : srcL+n ≤ lim.space) (hsrcR : srcR+n ≤ lim.space)
    (hdstL : dstL+t ≤ lim.space) (hdstR : dstR+t ≤ lim.space)
    (hsepIL : Apart indices t dstL t) (hsepIR : Apart indices t dstR t)
    (hsepLL : Apart srcL n dstL t) (hsepRL : Apart srcR n dstL t)
    (hsepRR : Apart srcR n dstR t) (hsepOut : Apart dstL t dstR t)
    (hindex : ∀ i < t, index i < n)
    (hreadI : ∀ i < t, μ (indices+i) = (index i : ℤ))
    (hreadL : ∀ i < n, μ (srcL+i) = left i) (hreadR : ∀ i < n, μ (srcR+i) = right i)
    (hwordL : ∀ i < n, |left i| ≤ lim.word) (hwordR : ∀ i < n, |right i| ≤ lim.word)
    (hd : d < lim.depth) :
    Meets lim program 1 d [indices,srcL,srcR,t,n,dstL,dstR] μ (time t)
      (fun _ ν => Seg ν dstL (List.ofFn fun i : Fin t => left (index i.val)) ∧
        Seg ν dstR (List.ofFn fun i : Fin t => right (index i.val)) ∧
        SameOutside2 μ ν dstL t dstR t) := by
  apply Meets.of_body (p := 1) (by rfl : program[1]? = some (body 0))
  unfold body time
  have hl := (LightReportingGather.program_meets (d := d+1) (μ := μ)
    index left hw hindices hsrcL hdstL hsepIL hsepLL hindex hreadI hreadL hwordL).append [body 0]
  (focus
    (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
    first | refine Ends.callToThen (hl _ (by omega)) ?_ ?_ ?_ ?_ | refine Ends.callToThen (hl) ?_ ?_ ?_ ?_
    on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, LightReportingGather.time] <;> first | omega | (ring_nf; omega)) | omega | (simp [LightReportingGather.time] <;> first | omega | (ring_nf; omega)))
    on_goal -1 => omega
    on_goal -1 => (focus
                    try have := Std.space_le (by assumption)
                    try have := Std.const_le (by assumption)
                    simp [Limits.Addr, abs_le, -abs_mul, LightReportingGather.time] <;> omega)
    on_goal -1 => (rintro ret μ₁ ⟨hleft,hkeepL⟩ <;> try with_unfolding_none refine Ends.skip ?_))
  have hiRead (i : ℕ) (hi : i < t) : μ₁ (indices+i) = (index i : ℤ) :=
    (hkeepL _ (by rcases hsepIL with h | h <;> omega)).trans (hreadI i hi)
  have hrRead (i : ℕ) (hi : i < n) : μ₁ (srcR+i) = right i :=
    (hkeepL _ (by rcases hsepRL with h | h <;> omega)).trans (hreadR i hi)
  have hr := (LightReportingGather.program_meets (d := d+1) (μ := μ₁)
    index right hw hindices hsrcR hdstR hsepIR hsepRR hindex hiRead hrRead hwordR).append [body 0]
  (focus
    (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
    first | refine Ends.callToThen (hr _ (by omega)) ?_ ?_ ?_ ?_ | refine Ends.callToThen (hr) ?_ ?_ ?_ ?_
    on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, LightReportingGather.time] <;> first | omega | (ring_nf; omega)) | omega | (simp [LightReportingGather.time] <;> first | omega | (ring_nf; omega)))
    on_goal -1 => omega
    on_goal -1 => (focus
                    try have := Std.space_le (by assumption)
                    try have := Std.const_le (by assumption)
                    simp [Limits.Addr, abs_le, -abs_mul, LightReportingGather.time] <;> omega)
    on_goal -1 => (rintro ret₂ μ₂ ⟨hright,hkeepR⟩ <;> try with_unfolding_none refine Ends.skip ?_))
  refine ⟨hleft.of_sameOutside hkeepR (by simpa only [List.length_ofFn] using hsepOut),hright,?_⟩
  intro i hi
  exact (hkeepR i hi.2).trans (hkeepL i hi.1)

theorem time_bound (t : ℕ) : time t ≤ 80*t+80 := by
  unfold time LightReportingGather.time
  omega

end ThreeSum.LightReportingGatherPair
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/


