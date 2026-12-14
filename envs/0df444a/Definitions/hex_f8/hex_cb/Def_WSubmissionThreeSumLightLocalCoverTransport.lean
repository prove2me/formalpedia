-- Prove2me | Definitions.hex_f8.hex_cb.Def_WSubmissionThreeSumLightLocalCoverTransport
-- name    : WSubmissionThreeSumLightLocalCoverTransport
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-14T16:08:08.132771+00:00
-- url     : https://prove2.me/theorems/f8cb0456-543d-5f40-96b0-56e99c468e34
-- title:
--   W module Submission.ThreeSum.LightLocalCoverTransport
-- statement:
--   Deterministic integer 3SUM in O(n^1.9202794081847461) word-RAM time: a single word-RAM program decides 3SUM on every instance, and for every kappa its running time is O(n^r) with r = 19202794081847461/10^16 on inputs of polynomial magnitude, for all sufficiently large word sizes. The internal threshold is 1920279408184742288378697551909589122/10^36, strictly below the stated rational. mvp593/math 3sum.
-- source:
--   mvp593/math 3sum/publish (Apache-2.0; Wang Jiong-han weighted cache, c0ldzy17/floration ternary construction, Wharton/Bojnal; benchmark Alman-Vassilevska Williams via Anthropic). Lean v4.33.1 native. Internal exponent 1920279408184742288378697551909589122/10^36; mission specialization at 19202794081847461/10^16 by norm_num.

import Definitions.hex_e2.hex_78.Def_WSubmissionThreeSumBooleanGreedy
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

/-!
# Exact transport of the Boolean greedy schedule

Relabeling targets by a bijection preserves every score. Mapping the
candidate list in its existing order then preserves the first-maximum tie
rule and the complete choice list, including repeated occurrences.
-/

namespace ThreeSum.LightLocalCoverTransport

open Finset

variable {Ω U : Type*} [Inhabited Ω] [DecidableEq U]

theorem choices_map
    (matrix : ℕ → ℕ → ℕ) (candidate : ℕ → Ω) (target : ℕ → U)
    (covers : Ω → U → Prop) [DecidableRel covers]
    {rows cols : ℕ} (hrows : 0 < rows)
    (hinj : Set.InjOn target (range cols))
    (hcover : ∀ i, ∀ j < cols, BooleanGreedy.covers matrix i j ↔ covers (candidate i) (target j))
    (rounds : ℕ) :
    (BooleanGreedy.choices matrix rows cols rounds).map candidate =
      Cover.greedyChoices ((List.range rows).map candidate) covers
        ((range cols).image target) rounds := by
  have hscore (old : Finset ℕ) (hold : old ⊆ range cols) (i : ℕ) :
      ((old.image target).filter (covers (candidate i))).card =
        (old.filter (BooleanGreedy.covers matrix i)).card := by
    rw [filter_image]
    have hfilter : (old.filter fun j => covers (candidate i) (target j)) =
        old.filter (BooleanGreedy.covers matrix i) := by
      apply filter_congr
      intro j hj
      exact (hcover i j (mem_range.mp (hold hj))).symm
    rw [hfilter]
    apply card_image_of_injOn
    intro a ha b hb he
    exact hinj (hold (mem_filter.mp ha).1) (hold (mem_filter.mp hb).1) he
  have hselect (old : Finset ℕ) (hold : old ⊆ range cols) :
      Cover.selectMap ((List.range rows).map candidate) covers (old.image target) =
        candidate (Cover.selectMap (List.range rows) (BooleanGreedy.covers matrix) old) := by
    unfold Cover.selectMap
    rw [IndexedGreedy.argmax_map]
    have hf : (fun x => ((old.image target).filter (covers x)).card) ∘ candidate =
        (fun i => (old.filter (BooleanGreedy.covers matrix i)).card) := by
      funext i
      exact hscore old hold i
    rw [hf,IndexedGreedy.argmax_range _ hrows]
    rfl
  have hstates : ∀ t,
      (BooleanGreedy.state matrix rows cols t).image target =
        Cover.greedyState ((List.range rows).map candidate) covers ((range cols).image target) t := by
    intro t
    induction t with
    | zero => rfl
    | succ t ih =>
      change ((BooleanGreedy.state matrix rows cols t).filter
          (fun j => ¬BooleanGreedy.covers matrix (BooleanGreedy.choice matrix rows cols t) j)).image target =
        (Cover.greedyState ((List.range rows).map candidate) covers ((range cols).image target) t).filter
          (fun u => ¬covers (Cover.selectMap ((List.range rows).map candidate) covers
            (Cover.greedyState ((List.range rows).map candidate) covers ((range cols).image target) t)) u)
      rw [← ih,hselect _ (BooleanGreedy.state_subset matrix rows cols t),filter_image]
      apply congrArg (Finset.image target)
      apply filter_congr
      intro j hj
      exact not_congr (hcover _ j (mem_range.mp (BooleanGreedy.state_subset matrix rows cols t hj)))
  induction rounds with
  | zero => rfl
  | succ t ih =>
    change (BooleanGreedy.choices matrix rows cols t ++ [BooleanGreedy.choice matrix rows cols t]).map candidate =
      Cover.greedyChoices ((List.range rows).map candidate) covers ((range cols).image target) t ++
        [Cover.selectMap ((List.range rows).map candidate) covers
          (Cover.greedyState ((List.range rows).map candidate) covers ((range cols).image target) t)]
    rw [List.map_append,List.map_singleton,ih,← hstates t,
      hselect _ (BooleanGreedy.state_subset matrix rows cols t)]
    rfl

end ThreeSum.LightLocalCoverTransport
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/


