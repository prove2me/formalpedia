-- Prove2me | Definitions.hex_92.hex_42.Def_WSubmissionThreeSumLightSourceBucketBuild
-- name    : WSubmissionThreeSumLightSourceBucketBuild
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-14T08:02:40.311162+00:00
-- url     : https://prove2.me/theorems/9242d04b-642d-51e1-8ef6-fe107f462b3e
-- title:
--   W module Submission.ThreeSum.LightSourceBucketBuild
-- statement:
--   Deterministic integer 3SUM in O(n^1.9202794081847461) word-RAM time: a single word-RAM program decides 3SUM on every instance, and for every kappa its running time is O(n^r) with r = 19202794081847461/10^16 on inputs of polynomial magnitude, for all sufficiently large word sizes. The internal threshold is 1920279408184742288378697551909589122/10^36, strictly below the stated rational. mvp593/math 3sum.
-- source:
--   mvp593/math 3sum/publish (Apache-2.0; Wang Jiong-han weighted cache, c0ldzy17/floration ternary construction, Wharton/Bojnal; benchmark Alman-Vassilevska Williams via Anthropic). Lean v4.33.1 native. Internal exponent 1920279408184742288378697551909589122/10^36; mission specialization at 19202794081847461/10^16 by norm_num.

import Definitions.hex_a1.hex_1a.Def_WSubmissionThreeSumLightSourceBucketFromHistogram
import Definitions.hex_6a.hex_7b.Def_WSubmissionThreeSumApspLangRegions
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

/-!
# Actual contiguous buckets from a generic residue-code array

This fixed program constructs its own count histogram, then exact prefix
offsets and an index scatter. No caller-supplied bucket lengths or lists are
assumed. It is shared by source extraction and output-sensitive residue joins.
-/

namespace ThreeSum.LightSourceBucketBuild

open Light SourceBuckets LightHistogram

set_option maxHeartbeats 1600000
set_option maxRecDepth 10000

def body (pHistogram pBuckets : ℕ) : Stmt :=
  .call pHistogram [v 0,v 1,v 5,v 6] 7 ;;
  .call pBuckets [v 0,v 1,v 2,v 3,v 4,v 5,v 6] 7

def time (N M : ℕ) : ℕ := histogramTime N M+LightSourceBucketFromHistogram.time N M+50

structure Procs (P : Program) (pMain : ℕ) where
  pHistogram : ℕ
  pFill : ℕ
  pBuckets : ℕ
  histogram : P[pHistogram]? = some (histogramBody pFill)
  fill : P[pFill]? = some fillBody
  buckets : LightSourceBucketFromHistogram.Procs P pBuckets
  main : P[pMain]? = some (body pHistogram pBuckets)

variable {lim : Limits} {P : Program} {d : ℕ}

theorem Procs.meets {pMain : ℕ} (C : Procs P pMain)
    {μ : ℕ → ℤ} {keys hist offsets cursor flat N M : ℕ} (key : ℕ → ℕ)
    (hw : (lim.space : ℤ) ≤ lim.word) (hd : d+1 < lim.depth)
    (hkeys : keys+N ≤ offsets) (hhist : hist+M ≤ offsets)
    (hsep : Apart keys N hist M)
    (hoffsets : offsets+M+1 ≤ cursor) (hcursor : cursor+M ≤ flat)
    (hspace : flat+N ≤ lim.space)
    (hkey : ∀ i < N, key i < M)
    (hread : ∀ i < N, μ (keys+i) = (key i : ℤ)) :
    Meets lim P pMain d [keys,hist,offsets,cursor,flat,N,M] μ (time N M)
      (fun _ ν => Stored ν key N M offsets flat ∧
        (∀ r < M, ν (hist+r) = (count key r N : ℤ)) ∧
        Kept μ ν hist ∧ SameOutside μ ν hist (flat+N-hist)) := by
  apply Meets.of_body C.main
  unfold body time
  have hh := histogram_meets (d := d+1) C.histogram C.fill (μ := μ)
    (src := keys) (dst := hist) (n := N) (p := M) key
    hw (by omega) (by omega) (by omega) hsep hread hkey
  (focus
    (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
    first | refine Ends.callToThen (hh _ (by omega)) ?_ ?_ ?_ ?_ | refine Ends.callToThen (hh) ?_ ?_ ?_ ?_
    on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, histogramTime,countTime,LightSourceBucketFromHistogram.time, LightSourceBucketOffsets.time,LightSourceBucketScatter.time] <;> first | omega | (ring_nf; omega)) | omega | (simp [histogramTime,countTime,LightSourceBucketFromHistogram.time, LightSourceBucketOffsets.time,LightSourceBucketScatter.time] <;> first | omega | (ring_nf; omega)))
    on_goal -1 => omega
    on_goal -1 => (focus
                    try have := Std.space_le (by assumption)
                    try have := Std.const_le (by assumption)
                    simp [Limits.Addr, abs_le, -abs_mul, histogramTime,countTime,LightSourceBucketFromHistogram.time, LightSourceBucketOffsets.time,LightSourceBucketScatter.time] <;> omega)
    on_goal -1 => (rintro r ν₁ ⟨counts,kept₁⟩ <;> try with_unfolding_none refine Ends.skip ?_))
  have hr : ∀ i < N, ν₁ (keys+i) = (key i : ℤ) := by
    intro i hi
    exact (kept₁ _ (by omega)).trans (hread i hi)
  have hb := C.buckets.meets (d := d+1) (μ := ν₁) (keys := keys) (hist := hist)
    (offsets := offsets) (cursor := cursor) (flat := flat) (N := N) (M := M)
    key hw (by omega) hkeys hhist hoffsets hcursor hspace hkey hr counts
  (focus
    (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
    first | refine Ends.callToThen (hb _ (by omega)) ?_ ?_ ?_ ?_ | refine Ends.callToThen (hb) ?_ ?_ ?_ ?_
    on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, histogramTime,countTime,LightSourceBucketFromHistogram.time, LightSourceBucketOffsets.time,LightSourceBucketScatter.time] <;> first | omega | (ring_nf; omega)) | omega | (simp [histogramTime,countTime,LightSourceBucketFromHistogram.time, LightSourceBucketOffsets.time,LightSourceBucketScatter.time] <;> first | omega | (ring_nf; omega)))
    on_goal -1 => omega
    on_goal -1 => (focus
                    try have := Std.space_le (by assumption)
                    try have := Std.const_le (by assumption)
                    simp [Limits.Addr, abs_le, -abs_mul, histogramTime,countTime,LightSourceBucketFromHistogram.time, LightSourceBucketOffsets.time,LightSourceBucketScatter.time] <;> omega)
    on_goal -1 => (rintro r ν₂ ⟨stored,kept₂,same₂⟩ <;> try with_unfolding_none refine Ends.skip ?_))
  refine ⟨stored,?_,?_,?_⟩
  · intro r hr
    exact (kept₂ _ (by omega)).trans (counts r hr)
  · intro a ha
    exact (kept₂ a (by omega)).trans (kept₁ a (Or.inl ha))
  · intro a ha
    exact (same₂ a (by omega)).trans (kept₁ a (by omega))

def program : Program :=
  [body 1 3,histogramBody 2,fillBody,LightSourceBucketFromHistogram.body 4 5,
    LightSourceBucketOffsets.body,LightSourceBucketScatter.body]

def programProcs : Procs program 0 := ⟨1,2,3,rfl,rfl,⟨4,5,rfl,rfl,rfl⟩,rfl⟩

theorem program_length : program.length = 6 := rfl

theorem time_bound (N M : ℕ) : time N M ≤ 300*(N+M+1) := by
  unfold time histogramTime countTime fillTime LightSourceBucketFromHistogram.time
    LightSourceBucketOffsets.time LightSourceBucketScatter.time
  omega

end ThreeSum.LightSourceBucketBuild
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/


