-- Prove2me | Definitions.hex_a1.hex_1a.Def_WSubmissionThreeSumLightSourceBucketFromHistogram
-- name    : WSubmissionThreeSumLightSourceBucketFromHistogram
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-14T08:02:26.958562+00:00
-- url     : https://prove2.me/theorems/a11aeb2e-09a9-5266-8047-17ced3282fd9
-- title:
--   W module Submission.ThreeSum.LightSourceBucketFromHistogram
-- statement:
--   Deterministic integer 3SUM in O(n^1.9202794081847461) word-RAM time: a single word-RAM program decides 3SUM on every instance, and for every kappa its running time is O(n^r) with r = 19202794081847461/10^16 on inputs of polynomial magnitude, for all sufficiently large word sizes. The internal threshold is 1920279408184742288378697551909589122/10^36, strictly below the stated rational. mvp593/math 3sum.
-- source:
--   mvp593/math 3sum/publish (Apache-2.0; Wang Jiong-han weighted cache, c0ldzy17/floration ternary construction, Wharton/Bojnal; benchmark Alman-Vassilevska Williams via Anthropic). Lean v4.33.1 native. Internal exponent 1920279408184742288378697551909589122/10^36; mission specialization at 19202794081847461/10^16 by norm_num.

import Definitions.hex_90.hex_41.Def_WSubmissionThreeSumLightSourceBucketOffsets
import Definitions.hex_bb.hex_63.Def_WSubmissionThreeSumLightSourceBucketScatter
import Definitions.hex_6a.hex_7b.Def_WSubmissionThreeSumApspLangRegions
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

/-!
# Retained code/count arrays to exact contiguous original-index buckets

This actual three-procedure program is generic in the residue code function.
It constructs prefix offsets and scatters every physical index exactly once.
The code and count arrays are retained for source stages and later joins.
-/

namespace ThreeSum.LightSourceBucketFromHistogram

open Light SourceBuckets LightHistogram

set_option maxHeartbeats 1500000
set_option maxRecDepth 10000

/-- Arguments: code array, histogram, offsets, cursor scratch, flat index
output, input count, residue count. -/
def body (pOffsets pScatter : ℕ) : Stmt :=
  .call pOffsets [v 1,v 2,v 3,v 6,v 5] 7 ;;
  .call pScatter [v 0,v 3,v 4,v 5,v 6] 7

def time (N M : ℕ) : ℕ :=
  LightSourceBucketOffsets.time M+LightSourceBucketScatter.time N+80

structure Procs (P : Program) (pMain : ℕ) where
  pOffsets : ℕ
  pScatter : ℕ
  offsets : P[pOffsets]? = some LightSourceBucketOffsets.body
  scatter : P[pScatter]? = some LightSourceBucketScatter.body
  main : P[pMain]? = some (body pOffsets pScatter)

variable {lim : Limits} {P : Program} {d : ℕ}

theorem Procs.meets {pMain : ℕ} (C : Procs P pMain)
    {μ : ℕ → ℤ} {keys hist offsets cursor flat N M : ℕ} (key : ℕ → ℕ)
    (hw : (lim.space : ℤ) ≤ lim.word) (hd : d < lim.depth)
    (hkeys : keys+N ≤ offsets) (hhist : hist+M ≤ offsets)
    (hoffsets : offsets+M+1 ≤ cursor) (hcursor : cursor+M ≤ flat)
    (hspace : flat+N ≤ lim.space)
    (hkey : ∀ i < N, key i < M)
    (hread : ∀ i < N, μ (keys+i) = (key i : ℤ))
    (hhistRead : ∀ r < M, μ (hist+r) = (count key r N : ℤ)) :
    Meets lim P pMain d [keys,hist,offsets,cursor,flat,N,M] μ (time N M)
      (fun _ ν => Stored ν key N M offsets flat ∧ Kept μ ν offsets ∧
        SameOutside μ ν offsets (flat+N-offsets)) := by
  have hN : (N : ℤ) ≤ lim.word :=
    (Int.ofNat_le.mpr (show N ≤ lim.space by omega)).trans hw
  apply Meets.of_body C.main
  unfold body time
  have ho := LightSourceBucketOffsets.meets (d := d+1) C.offsets (μ := μ)
    (hist := hist) (offsets := offsets) (cursor := cursor) (M := M) (N := N)
    key hw hN hhist hoffsets (by omega) hkey hhistRead
  (focus
    (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
    first | refine Ends.callToThen (ho _ (by omega)) ?_ ?_ ?_ ?_ | refine Ends.callToThen (ho) ?_ ?_ ?_ ?_
    on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, LightSourceBucketOffsets.time,LightSourceBucketScatter.time] <;> first | omega | (ring_nf; omega)) | omega | (simp [LightSourceBucketOffsets.time,LightSourceBucketScatter.time] <;> first | omega | (ring_nf; omega)))
    on_goal -1 => omega
    on_goal -1 => (focus
                    try have := Std.space_le (by assumption)
                    try have := Std.const_le (by assumption)
                    simp [Limits.Addr, abs_le, -abs_mul, LightSourceBucketOffsets.time,LightSourceBucketScatter.time] <;> omega)
    on_goal -1 => (rintro r ν₁ ⟨offRead,curRead,kept₁⟩ <;> try with_unfolding_none refine Ends.skip ?_))
  have hr : ∀ i < N, ν₁ (keys+i) = (key i : ℤ) := by
    intro i hi
    exact (kept₁ _ (Or.inl (by omega))).trans (hread i hi)
  have hs := LightSourceBucketScatter.meets (d := d+1) C.scatter (μ := ν₁)
    (keys := keys) (cursor := cursor) (flat := flat) (N := N) (M := M)
    key hw (by omega) hcursor hspace hkey hr curRead
  (focus
    (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
    first | refine Ends.callToThen (hs _ (by omega)) ?_ ?_ ?_ ?_ | refine Ends.callToThen (hs) ?_ ?_ ?_ ?_
    on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, LightSourceBucketOffsets.time,LightSourceBucketScatter.time] <;> first | omega | (ring_nf; omega)) | omega | (simp [LightSourceBucketOffsets.time,LightSourceBucketScatter.time] <;> first | omega | (ring_nf; omega)))
    on_goal -1 => omega
    on_goal -1 => (focus
                    try have := Std.space_le (by assumption)
                    try have := Std.const_le (by assumption)
                    simp [Limits.Addr, abs_le, -abs_mul, LightSourceBucketOffsets.time,LightSourceBucketScatter.time] <;> omega)
    on_goal -1 => (rintro r ν₂ ⟨indices,_,kept₂⟩ <;> try with_unfolding_none refine Ends.skip ?_))
  refine ⟨⟨?_,indices⟩,?_,?_⟩
  · intro r hr
    exact (kept₂ _ (Or.inl (by omega))).trans (offRead r hr)
  · intro a ha
    exact (kept₂ a (Or.inl (by omega))).trans (kept₁ a (Or.inl ha))
  · intro a ha
    exact (kept₂ a (by omega)).trans (kept₁ a (by omega))

def program : Program :=
  [body 1 2,LightSourceBucketOffsets.body,LightSourceBucketScatter.body]

def programProcs : Procs program 0 := ⟨1,2,rfl,rfl,rfl⟩

theorem time_bound (N M : ℕ) : time N M ≤ 220*(N+M+1) := by
  unfold time LightSourceBucketOffsets.time LightSourceBucketScatter.time
  omega

end ThreeSum.LightSourceBucketFromHistogram
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/


