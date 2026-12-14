-- Prove2me | Definitions.hex_e4.hex_0b.Def_WSubmissionThreeSumIndexedGreedy
-- name    : WSubmissionThreeSumIndexedGreedy
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-14T16:07:08.809226+00:00
-- url     : https://prove2.me/theorems/e40b63c7-16a6-50bc-b3e2-b1a5c6505c0e
-- title:
--   W module Submission.ThreeSum.IndexedGreedy
-- statement:
--   Deterministic integer 3SUM in O(n^1.9202794081847461) word-RAM time: a single word-RAM program decides 3SUM on every instance, and for every kappa its running time is O(n^r) with r = 19202794081847461/10^16 on inputs of polynomial magnitude, for all sufficiently large word sizes. The internal threshold is 1920279408184742288378697551909589122/10^36, strictly below the stated rational. mvp593/math 3sum.
-- source:
--   mvp593/math 3sum/publish (Apache-2.0; Wang Jiong-han weighted cache, c0ldzy17/floration ternary construction, Wharton/Bojnal; benchmark Alman-Vassilevska Williams via Anthropic). Lean v4.33.1 native. Internal exponent 1920279408184742288378697551909589122/10^36; mission specialization at 19202794081847461/10^16 by norm_num.

import Definitions.hex_12.hex_f8.Def_WSubmissionThreeSumGreedy
import Definitions.hex_2d.hex_73.Def_WSubmissionThreeSumLightMinimum
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

/-!
# Linking array extrema to the finite greedy-cover definition

The program scans indices in increasing order and retains the first
maximum. This is exactly the tie rule in `List.argmax` used by the
mathematical cover construction.
-/

namespace ThreeSum.IndexedGreedy

open LightMinimum

theorem argmax_range (f : ℕ → ℕ) {n : ℕ} (hn : 0 < n) :
    (List.range n).argmax f = some (least (fun i => -(f i : ℤ)) n) := by
  induction n with
  | zero => omega
  | succ n ih =>
    cases n with
    | zero => simp [least]
    | succ n =>
      rw [List.range_succ,List.argmax_concat,ih (by omega)]
      change (if f (least (fun i => -(f i : ℤ)) (n+1)) < f (n+1)
        then some (n+1) else some (least (fun i => -(f i : ℤ)) (n+1))) =
        some (if -(f (n+1) : ℤ) < -(f (least (fun i => -(f i : ℤ)) (n+1)) : ℤ)
          then n+1 else least (fun i => -(f i : ℤ)) (n+1))
      split_ifs <;> first | rfl | omega

theorem argmax_map {α β : Type*} (g : α → β) (f : β → ℕ) (xs : List α) :
    (xs.map g).argmax f = (xs.argmax (f ∘ g)).map g := by
  induction xs using List.reverseRecOn with
  | nil => simp
  | append_singleton xs x ih =>
    rw [List.map_append,List.map_singleton,List.argmax_concat,ih,List.argmax_concat]
    cases h : xs.argmax (f ∘ g) with
    | none => rfl
    | some y =>
      simp only [Option.map_some,Function.comp_apply]
      split <;> rfl

theorem selectMap_indices {U : Type*} [DecidableEq U]
    (covers : ℕ → U → Prop) [DecidableRel covers]
    (targets : Finset U) {n : ℕ} (hn : 0 < n) :
    Cover.selectMap (List.range n) covers targets =
      least (fun i => -((targets.filter (covers i)).card : ℤ)) n := by
  unfold Cover.selectMap
  rw [argmax_range _ hn]
  rfl

theorem selectMap_mapped {α : Type*} [Inhabited α]
    {U : Type*} [DecidableEq U]
    (g : ℕ → α) (covers : α → U → Prop) [DecidableRel covers]
    (targets : Finset U) {n : ℕ} (hn : 0 < n) :
    Cover.selectMap ((List.range n).map g) covers targets =
      g (least (fun i => -((targets.filter (covers (g i))).card : ℤ)) n) := by
  unfold Cover.selectMap
  rw [argmax_map,argmax_range _ hn]
  rfl

end ThreeSum.IndexedGreedy
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/


