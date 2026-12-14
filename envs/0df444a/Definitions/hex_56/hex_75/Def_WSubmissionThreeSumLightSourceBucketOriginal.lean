-- Prove2me | Definitions.hex_56.hex_75.Def_WSubmissionThreeSumLightSourceBucketOriginal
-- name    : WSubmissionThreeSumLightSourceBucketOriginal
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-14T17:14:07.670407+00:00
-- url     : https://prove2.me/theorems/567508ca-ecf7-58ec-9f73-581c9246ede3
-- title:
--   W module Submission.ThreeSum.LightSourceBucketOriginal
-- statement:
--   Deterministic integer 3SUM in O(n^1.9202794081847461) word-RAM time: a single word-RAM program decides 3SUM on every instance, and for every kappa its running time is O(n^r) with r = 19202794081847461/10^16 on inputs of polynomial magnitude, for all sufficiently large word sizes. The internal threshold is 1920279408184742288378697551909589122/10^36, strictly below the stated rational. mvp593/math 3sum.
-- source:
--   mvp593/math 3sum/publish (Apache-2.0; Wang Jiong-han weighted cache, c0ldzy17/floration ternary construction, Wharton/Bojnal; benchmark Alman-Vassilevska Williams via Anthropic). Lean v4.33.1 native. Internal exponent 1920279408184742288378697551909589122/10^36; mission specialization at 19202794081847461/10^16 by norm_num.

import Definitions.hex_a1.hex_1a.Def_WSubmissionThreeSumLightSourceBucketFromHistogram
import Definitions.hex_71.hex_92.Def_WSubmissionThreeSumLightSourceHistogram
import Definitions.hex_6a.hex_7b.Def_WSubmissionThreeSumApspLangRegions
import Definitions.hex_ba.hex_ac.Def_WSubmissionThreeSumApspLangTactics
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

/-!
# Original signed inputs to retained histograms and exact index buckets

The actual code/histogram constructor runs once, followed by linear prefix
and scatter passes. Both source transforms and terminal Cartesian reporting
reuse these same counts and original-index fibers.
-/

namespace ThreeSum.LightSourceBucketOriginal

open Light SourceBuckets LightHistogram

set_option maxHeartbeats 1800000
set_option maxRecDepth 10000

def body (pSource pBuckets : ℕ) : Stmt :=
  .call pSource [v 0,v 5,v 1,v 2,v 3,v 6,v 10,v 4] 11 ;;
  .call pBuckets [v 6,v 5,v 7,v 8,v 9,v 1,v 3] 11

def time (N p m U D : ℕ) : ℕ :=
  LightSourceHistogram.time N p m U D+LightSourceBucketFromHistogram.time N m+50

structure Procs (P : Program) (pMain : ℕ) where
  pSource : ℕ
  pBuckets : ℕ
  sourceProcs : LightSourceHistogram.Procs P pSource
  buckets : LightSourceBucketFromHistogram.Procs P pBuckets
  main : P[pMain]? = some (body pSource pBuckets)

variable {lim : Limits} {P : Program} {d : ℕ}

theorem Procs.meets {pMain : ℕ} (C : Procs P pMain)
    {μ : ℕ → ℤ} {src N p m hist codes offsets cursor flat work U D : ℕ} {shift : ℤ}
    (hw : (lim.space : ℤ) ≤ lim.word) (hd : d+2 < lim.depth)
    (hp : 0 < p) (hm : 0 < m)
    (hsrc : src+N ≤ hist) (hhist : hist+m ≤ codes) (hcodes : codes+N ≤ offsets)
    (hoffsets : offsets+m+1 ≤ cursor) (hcursor : cursor+m ≤ flat) (hflat : flat+N ≤ work)
    (hspace : LightSourceResidues.space work p U D ≤ lim.space)
    (hshift : |shift| ≤ (D : ℤ))
    (hword : (LightSourceResidues.word p m U D : ℤ) ≤ lim.word)
    (hvalues : ∀ i < N, |μ (src+i)| ≤ (U : ℤ)) :
    Meets lim P pMain d
      [(src : ℤ),(N : ℤ),(p : ℤ),(m : ℤ),shift,(hist : ℤ),(codes : ℤ),
        (offsets : ℤ),(cursor : ℤ),(flat : ℤ),(work : ℤ)]
      μ (time N p m U D) (fun _ ν =>
        Stored ν (fun i => LightSourceResidues.key p m shift (μ (src+i))) N m offsets flat ∧
        (∀ r < m, ν (hist+r) = (count
          (fun i => LightSourceResidues.key p m shift (μ (src+i))) r N : ℤ)) ∧
        (∀ i < N, ν (codes+i) = (LightSourceResidues.key p m shift (μ (src+i)) : ℤ)) ∧
        Kept μ ν hist) := by
  have hwork : work ≤ lim.space := by
    unfold LightSourceResidues.space at hspace
    omega
  apply Meets.of_body C.main
  unfold body time
  have hs := C.sourceProcs.meets (d := d+1) (μ := μ) (src := src) (hist := hist)
    (n := N) (p := p) (m := m) (codes := codes) (work := work) (U := U) (D := D)
    (shift := shift) hw (by omega) hp hm (by omega) hhist (by omega) hspace hshift hword hvalues
  (focus
    (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
    first | refine Ends.callToThen (hs _ (by omega)) ?_ ?_ ?_ ?_ | refine Ends.callToThen (hs) ?_ ?_ ?_ ?_
    on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, LightSourceHistogram.time,LightSourceResidues.time, LightSourceBucketFromHistogram.time,LightSourceBucketOffsets.time,LightSourceBucketScatter.time] <;> first | omega | (ring_nf; omega)) | omega | (simp [LightSourceHistogram.time,LightSourceResidues.time, LightSourceBucketFromHistogram.time,LightSourceBucketOffsets.time,LightSourceBucketScatter.time] <;> first | omega | (ring_nf; omega)))
    on_goal -1 => omega
    on_goal -1 => (focus
                    try have := Std.space_le (by assumption)
                    try have := Std.const_le (by assumption)
                    simp [Limits.Addr, abs_le, -abs_mul, LightSourceHistogram.time,LightSourceResidues.time, LightSourceBucketFromHistogram.time,LightSourceBucketOffsets.time,LightSourceBucketScatter.time] <;> omega)
    on_goal -1 => (rintro r ν₁ ⟨keys,counts,kept₁⟩ <;> try with_unfolding_none refine Ends.skip ?_))
  have hb := C.buckets.meets (d := d+1) (μ := ν₁) (keys := codes) (hist := hist)
    (offsets := offsets) (cursor := cursor) (flat := flat) (N := N) (M := m)
    (fun i => LightSourceResidues.key p m shift (μ (src+i))) hw (by omega) hcodes (by omega)
    hoffsets hcursor (by omega) (fun i _ => LightSourceResidues.key_lt hm shift (μ (src+i)))
    keys counts
  (focus
    (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
    first | refine Ends.callToThen (hb _ (by omega)) ?_ ?_ ?_ ?_ | refine Ends.callToThen (hb) ?_ ?_ ?_ ?_
    on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, LightSourceHistogram.time,LightSourceResidues.time, LightSourceBucketFromHistogram.time,LightSourceBucketOffsets.time,LightSourceBucketScatter.time] <;> first | omega | (ring_nf; omega)) | omega | (simp [LightSourceHistogram.time,LightSourceResidues.time, LightSourceBucketFromHistogram.time,LightSourceBucketOffsets.time,LightSourceBucketScatter.time] <;> first | omega | (ring_nf; omega)))
    on_goal -1 => omega
    on_goal -1 => (focus
                    try have := Std.space_le (by assumption)
                    try have := Std.const_le (by assumption)
                    simp [Limits.Addr, abs_le, -abs_mul, LightSourceHistogram.time,LightSourceResidues.time, LightSourceBucketFromHistogram.time,LightSourceBucketOffsets.time,LightSourceBucketScatter.time] <;> omega)
    on_goal -1 => (rintro r ν₂ ⟨stored,kept₂,_⟩ <;> try with_unfolding_none refine Ends.skip ?_))
  refine ⟨stored,?_,?_,?_⟩
  · intro r hr
    exact (kept₂ _ (by omega)).trans (counts r hr)
  · intro i hi
    exact (kept₂ _ (by omega)).trans (keys i hi)
  · intro a ha
    exact (kept₂ a (by omega)).trans (kept₁ a ⟨by omega,Or.inl ha⟩)

def program : Program :=
  [body 1 6,LightSourceHistogram.body 2 4,LightSourceResidues.body 3,emodBody,
    histogramBody 5,fillBody,LightSourceBucketFromHistogram.body 7 8,
    LightSourceBucketOffsets.body,LightSourceBucketScatter.body]

def programProcs : Procs program 0 :=
  ⟨1,6,⟨2,3,4,5,rfl,rfl,rfl,rfl,rfl⟩,⟨7,8,rfl,rfl,rfl⟩,rfl⟩

theorem program_length : program.length = 9 := rfl

theorem time_bound (N p m U D : ℕ) :
    time N p m U D ≤ 498*N*(Nat.log 2 (U+1)+Nat.log 2 (p+D+1)+1)+233*m+333 := by
  have hh := LightSourceHistogram.time_bound N p m U D
  have hb := LightSourceBucketFromHistogram.time_bound N m
  unfold time
  nlinarith

end ThreeSum.LightSourceBucketOriginal
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/


