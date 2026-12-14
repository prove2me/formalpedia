-- Prove2me | Definitions.hex_6c.hex_fb.Def_WSubmissionThreeSumLightSourceBucketSetup
-- name    : WSubmissionThreeSumLightSourceBucketSetup
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-14T08:02:58.249161+00:00
-- url     : https://prove2.me/theorems/6cfb91d3-5fb5-54bf-b3cb-7fa74cc1e28a
-- title:
--   W module Submission.ThreeSum.LightSourceBucketSetup
-- statement:
--   Deterministic integer 3SUM in O(n^1.9202794081847461) word-RAM time: a single word-RAM program decides 3SUM on every instance, and for every kappa its running time is O(n^r) with r = 19202794081847461/10^16 on inputs of polynomial magnitude, for all sufficiently large word sizes. The internal threshold is 1920279408184742288378697551909589122/10^36, strictly below the stated rational. mvp593/math 3sum.
-- source:
--   mvp593/math 3sum/publish (Apache-2.0; Wang Jiong-han weighted cache, c0ldzy17/floration ternary construction, Wharton/Bojnal; benchmark Alman-Vassilevska Williams via Anthropic). Lean v4.33.1 native. Internal exponent 1920279408184742288378697551909589122/10^36; mission specialization at 19202794081847461/10^16 by norm_num.

import Definitions.hex_92.hex_42.Def_WSubmissionThreeSumLightSourceBucketBuild
import Definitions.hex_88.hex_de.Def_WSubmissionThreeSumSourceBucketView
import Definitions.hex_6a.hex_7b.Def_WSubmissionThreeSumApspLangRegions
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

/-!
# Packed generic residue buckets from four scalar arguments

Only the code-array base, item count, positive residue count, and free pointer are
supplied. The program computes every histogram/offset/cursor/index address
and returns the next free address. Its exact fibers serve both source
reporting and the wanted-record residue join.
-/

namespace ThreeSum.LightSourceBucketSetup

open Light SourceBuckets LightHistogram

set_option maxHeartbeats 1800000
set_option maxRecDepth 10000

def hist (base : ℕ) : ℕ := base
def offsets (base M : ℕ) : ℕ := base+M
def cursor (base M : ℕ) : ℕ := base+2*M+1
def flat (base M : ℕ) : ℕ := base+3*M+1
def next (base N M : ℕ) : ℕ := base+3*M+1+N

def body (pBuild : ℕ) : Stmt :=
  .set 4 (v 3 +' v 2) ;;
  .set 5 (v 3 +' k 2 *' v 2 +' k 1) ;;
  .set 6 (v 3 +' k 3 *' v 2 +' k 1) ;;
  .set 7 (v 6 +' v 1) ;;
  .call pBuild [v 0,v 3,v 4,v 5,v 6,v 1,v 2] 8 ;;
  .set 0 (v 7)

def time (N M : ℕ) : ℕ := LightSourceBucketBuild.time N M+200

structure Procs (P : Program) (pMain : ℕ) where
  pBuild : ℕ
  build : LightSourceBucketBuild.Procs P pBuild
  main : P[pMain]? = some (body pBuild)

variable {lim : Limits} {P : Program} {d : ℕ}

theorem Procs.meets {pMain : ℕ} (C : Procs P pMain)
    {μ : ℕ → ℤ} {keys N M base : ℕ} (key : ℕ → ℕ)
    (hw : (lim.space : ℤ) ≤ lim.word) (hd : d+2 < lim.depth) (hM : 0 < M)
    (hkeys : keys+N ≤ base) (hspace : next base N M ≤ lim.space)
    (hkey : ∀ i < N, key i < M) (hread : ∀ i < N, μ (keys+i) = (key i : ℤ)) :
    Meets lim P pMain d [keys,N,M,base] μ (time N M)
      (fun r ν => r = (next base N M : ℤ) ∧
        Stored ν key N M (offsets base M) (flat base M) ∧
        (∀ j < M, ν (hist base+j) = (count key j N : ℤ)) ∧ Kept μ ν base) := by
  have hspace' : base+3*M+1+N ≤ lim.space := hspace
  have htwo : (2*(M : ℤ)) ≤ lim.word :=
    (by exact_mod_cast (show 2*M ≤ lim.space by omega) : (2*(M : ℤ)) ≤ lim.space).trans hw
  have hthree : (3*(M : ℤ)) ≤ lim.word :=
    (by exact_mod_cast (show 3*M ≤ lim.space by omega) : (3*(M : ℤ)) ≤ lim.space).trans hw
  apply Meets.of_body C.main
  unfold body time
  (focus
    (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
    refine Ends.setToThen (offsets base M : ℕ) ?_ ?_ ?_
    on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, offsets] <;> first | omega | (ring_nf; omega)) | omega | (simp [offsets] <;> first | omega | (ring_nf; omega)))
    on_goal -1 => (focus
                    try have := Std.space_le (by assumption)
                    try have := Std.const_le (by assumption)
                    simp [Limits.Addr, abs_le, -abs_mul, offsets] <;> omega)
    try with_unfolding_none refine Ends.skip ?_)
  (focus
    (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
    refine Ends.setToThen (cursor base M : ℕ) ?_ ?_ ?_
    on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, cursor] <;> first | omega | (ring_nf; omega)) | omega | (simp [cursor] <;> first | omega | (ring_nf; omega)))
    on_goal -1 => (focus
                    try have := Std.space_le (by assumption)
                    try have := Std.const_le (by assumption)
                    simp [Limits.Addr, abs_le, -abs_mul, cursor] <;> omega)
    try with_unfolding_none refine Ends.skip ?_)
  (focus
    (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
    refine Ends.setToThen (flat base M : ℕ) ?_ ?_ ?_
    on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, flat] <;> first | omega | (ring_nf; omega)) | omega | (simp [flat] <;> first | omega | (ring_nf; omega)))
    on_goal -1 => (focus
                    try have := Std.space_le (by assumption)
                    try have := Std.const_le (by assumption)
                    simp [Limits.Addr, abs_le, -abs_mul, flat] <;> omega)
    try with_unfolding_none refine Ends.skip ?_)
  (focus
    (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
    refine Ends.setToThen (next base N M : ℕ) ?_ ?_ ?_
    on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, next,flat] <;> first | omega | (ring_nf; omega)) | omega | (simp [next,flat] <;> first | omega | (ring_nf; omega)))
    on_goal -1 => (focus
                    try have := Std.space_le (by assumption)
                    try have := Std.const_le (by assumption)
                    simp [Limits.Addr, abs_le, -abs_mul, next,flat] <;> omega)
    try with_unfolding_none refine Ends.skip ?_)
  have hb := C.build.meets (d := d+1) (μ := μ) (keys := keys) (hist := hist base)
    (offsets := offsets base M) (cursor := cursor base M) (flat := flat base M)
    (N := N) (M := M) key hw (by omega) (by unfold offsets; omega)
    (by unfold hist offsets; omega) (Or.inl hkeys) (by unfold offsets cursor; omega)
    (by unfold cursor flat; omega) hspace hkey hread
  (focus
    (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
    first | refine Ends.callToThen (hb _ (by omega)) ?_ ?_ ?_ ?_ | refine Ends.callToThen (hb) ?_ ?_ ?_ ?_
    on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, LightSourceBucketBuild.time,hist,offsets,cursor,flat,next] <;> first | omega | (ring_nf; omega)) | omega | (simp [LightSourceBucketBuild.time,hist,offsets,cursor,flat,next] <;> first | omega | (ring_nf; omega)))
    on_goal -1 => omega
    on_goal -1 => (focus
                    try have := Std.space_le (by assumption)
                    try have := Std.const_le (by assumption)
                    simp [Limits.Addr, abs_le, -abs_mul, LightSourceBucketBuild.time,hist,offsets,cursor,flat,next] <;> omega)
    on_goal -1 => (rintro r ν ⟨stored,counts,kept,_⟩ <;> try with_unfolding_none refine Ends.skip ?_))
  (focus
    (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
    refine Ends.setToThen (next base N M : ℕ) ?_ ?_ ?_
    on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, next] <;> first | omega | (ring_nf; omega)) | omega | (simp [next] <;> first | omega | (ring_nf; omega)))
    on_goal -1 => (focus
                    try have := Std.space_le (by assumption)
                    try have := Std.const_le (by assumption)
                    simp [Limits.Addr, abs_le, -abs_mul, next] <;> omega)
    try with_unfolding_none refine Ends.skip ?_)
  exact ⟨rfl,stored,counts,kept⟩

def program : Program :=
  [body 1,LightSourceBucketBuild.body 2 4,histogramBody 3,fillBody,
    LightSourceBucketFromHistogram.body 5 6,LightSourceBucketOffsets.body,LightSourceBucketScatter.body]

def programProcs : Procs program 0 :=
  ⟨1,⟨2,3,4,rfl,rfl,⟨5,6,rfl,rfl,rfl⟩,rfl⟩,rfl⟩

theorem program_length : program.length = 7 := rfl

theorem time_bound (N M : ℕ) : time N M ≤ 500*(N+M+1) := by
  have hb := LightSourceBucketBuild.time_bound N M
  unfold time
  omega

end ThreeSum.LightSourceBucketSetup
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/


