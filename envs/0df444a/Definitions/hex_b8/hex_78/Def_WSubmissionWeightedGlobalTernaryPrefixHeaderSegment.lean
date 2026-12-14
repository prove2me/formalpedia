-- Prove2me | Definitions.hex_b8.hex_78.Def_WSubmissionWeightedGlobalTernaryPrefixHeaderSegment
-- name    : WSubmissionWeightedGlobalTernaryPrefixHeaderSegment
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-14T19:56:16.414403+00:00
-- url     : https://prove2.me/theorems/b8783111-fae2-5f9f-a22e-5950303ef1ee
-- title:
--   W module Submission.Weighted.Global.TernaryPrefixHeaderSegment
-- statement:
--   Deterministic integer 3SUM in O(n^1.9202794081847461) word-RAM time: a single word-RAM program decides 3SUM on every instance, and for every kappa its running time is O(n^r) with r = 19202794081847461/10^16 on inputs of polynomial magnitude, for all sufficiently large word sizes. The internal threshold is 1920279408184742288378697551909589122/10^36, strictly below the stated rational. mvp593/math 3sum.
-- source:
--   mvp593/math 3sum/publish (Apache-2.0; Wang Jiong-han weighted cache, c0ldzy17/floration ternary construction, Wharton/Bojnal; benchmark Alman-Vassilevska Williams via Anthropic). Lean v4.33.1 native. Internal exponent 1920279408184742288378697551909589122/10^36; mission specialization at 19202794081847461/10^16 by norm_num.

import Definitions.hex_1e.hex_ae.Def_WSubmissionWeightedGlobalBank
import Definitions.hex_0a.hex_11.Def_WSubmissionWeightedGlobalLightTernaryPrefixHeader
import Definitions.hex_6a.hex_7b.Def_WSubmissionThreeSumApspLangRegions
import Definitions.hex_ba.hex_ac.Def_WSubmissionThreeSumApspLangTactics
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
/-
Adapted from proof-factory/3sum-bound, commit
8af82141280754b0c46d3dacb926426265da6f99. Apache-2.0.
Global caller migration for weighted caches and the new rational type.
This source is a proof obligation until it has passed Lean checking.
-/

namespace ThreeSum.LightWeightedGlobalPrefixHeader
open Light
set_option maxHeartbeats 4000000

def patchList (loc : ℕ→ℤ) : List ℤ→ List (ℕ×ℕ)→ List ℤ
  | xs,[]=>xs
  | xs,(i,r)::fs=>patchList loc (xs.set i (loc r)) fs

@[simp] theorem patchList_length (loc : ℕ→ℤ) (xs : List ℤ) (fs : List (ℕ×ℕ)) :
    (patchList loc xs fs).length=xs.length :=by
  induction fs generalizing xs with
  | nil=>rfl
  | cons f fs ih=>simp only [patchList,ih,List.length_set]

theorem store_seg {μ : ℕ→ℤ} {base : ℕ} {xs : List ℤ} (hs : Seg μ base xs)
    (i : ℕ) (z : ℤ) : Seg (Function.update μ (base+i) z) base (xs.set i z) :=by
  intro j hj
  have hjs : j<xs.length :=by simpa using hj
  by_cases he : j=i
  · subst j
    simp [List.getElem_set_self,hjs]
  · rw [Function.update_of_ne (by omega),hs j hjs]
    exact (List.getElem_set_of_ne (Ne.symm he) z hj).symm

theorem patch_seg {μ : ℕ→ℤ} {base : ℕ} {xs : List ℤ} (hs : Seg μ base xs)
    (loc : ℕ→ℤ) (fs : List (ℕ×ℕ)) :
    Seg (patch base loc μ fs) base (patchList loc xs fs) :=by
  induction fs generalizing μ xs with
  | nil=>exact hs
  | cons f fs ih=>exact ih (store_seg hs f.1 (loc f.2))

def resultHeader (templateValues : List ℤ)
    (template live hdr s m p power alpha2 alphaRank localQ radix J N T L groups nb bank powers Fbase Gbase : ℕ)
    (ret : ℤ) : List ℤ :=
  (patchList
    (frame (args template live hdr s m p power alpha2 alphaRank localQ radix J++
      locals N T L groups nb bank powers s p power alpha2 alphaRank localQ radix Fbase Gbase++[ret]))
    templateValues LightWeightedGlobalPrefixLoop.headerWrites).set 104 0

@[simp] theorem resultHeader_length (xs : List ℤ)
    (template live hdr s m p power alpha2 alphaRank localQ radix J N T L groups nb bank powers Fbase Gbase : ℕ)
    (ret : ℤ) :
    (resultHeader xs template live hdr s m p power alpha2 alphaRank localQ radix J N T L groups nb bank powers Fbase Gbase ret).length=xs.length :=by
  simp [resultHeader]

/-- Exact segment conversion for the actual finite header writes. -/
theorem result_segment {μ μ₀ ν : ℕ→ℤ} {template live hdr s m p power alpha2 alphaRank localQ radix J
    N T L groups nb bank powers Fbase Gbase : ℕ} {ret : ℤ} {xs : List ℤ}
    (hlen : xs.length=106) (hxs : Seg μ template xs)
    (hcopy : ∀i<106, μ₀ (live+i)=μ (template+i))
    (hν : ν=Function.update (patch live
      (frame (args template live hdr s m p power alpha2 alphaRank localQ radix J++
        locals N T L groups nb bank powers s p power alpha2 alphaRank localQ radix Fbase Gbase++[ret]))
      μ₀ LightWeightedGlobalPrefixLoop.headerWrites) (live+104) 0) :
    Seg ν live (resultHeader xs template live hdr s m p power alpha2 alphaRank localQ radix J
      N T L groups nb bank powers Fbase Gbase ret) :=by
  have hc : Seg μ₀ live xs :=by
    intro i hi
    exact (hcopy i (by omega)).trans (hxs i hi)
  subst ν
  exact store_seg (patch_seg hc _ _) 104 0

end ThreeSum.LightWeightedGlobalPrefixHeader
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/


