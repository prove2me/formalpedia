-- Prove2me | Definitions.hex_d5.hex_47.Def_WSubmissionWeightedGlobalTernaryTupleDictionaryLookup
-- name    : WSubmissionWeightedGlobalTernaryTupleDictionaryLookup
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-14T12:28:01.770102+00:00
-- url     : https://prove2.me/theorems/d5477dcc-f059-5222-9c2b-9a1feb6e98b6
-- title:
--   W module Submission.Weighted.Global.TernaryTupleDictionaryLookup
-- statement:
--   Deterministic integer 3SUM in O(n^1.9202794081847461) word-RAM time: a single word-RAM program decides 3SUM on every instance, and for every kappa its running time is O(n^r) with r = 19202794081847461/10^16 on inputs of polynomial magnitude, for all sufficiently large word sizes. The internal threshold is 1920279408184742288378697551909589122/10^36, strictly below the stated rational. mvp593/math 3sum.
-- source:
--   mvp593/math 3sum/publish (Apache-2.0; Wang Jiong-han weighted cache, c0ldzy17/floration ternary construction, Wharton/Bojnal; benchmark Alman-Vassilevska Williams via Anthropic). Lean v4.33.1 native. Internal exponent 1920279408184742288378697551909589122/10^36; mission specialization at 19202794081847461/10^16 by norm_num.

import Definitions.hex_1e.hex_ae.Def_WSubmissionWeightedGlobalBank
import Definitions.hex_01.hex_64.Def_WSubmissionWeightedGlobalTernaryNativeTupleWitness
import Definitions.hex_29.hex_8b.Def_WSubmissionThreeSumTernarySourceExecutionFactory
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
/-
Adapted from proof-factory/3sum-bound, commit
8af82141280754b0c46d3dacb926426265da6f99. Apache-2.0.
Global caller migration for weighted caches and the new rational type.
This source is a proof obligation until it has passed Lean checking.
-/

noncomputable section
namespace ThreeSum.WeightedGlobalTupleDictionaryLookup
open LightTernarySourceHost
set_option maxHeartbeats 2000000

theorem tuple_lookup {A : Type*} (base : List A) (r : ℕ) (xs : List A)
    (hx : xs∈RadixKeyLists.tuples base r) :
    ∃ j : ℕ, j<base.length^r ∧ ∀ (raw : A→ℤ) (p : ℕ),
      dictionary (base.map raw) p r j=Radix.positionalHash (p : ℤ) raw xs := by
  obtain ⟨j,hj⟩ := List.mem_iff_get.mp hx
  refine ⟨j.val,?_,?_⟩
  · simpa only [RadixKeyLists.tuples_length] using j.isLt
  · intro raw p
    unfold dictionary
    rw [RadixKeyLists.values_eq_map]
    simp only [List.getD,List.getElem?_map]
    have hget : (RadixKeyLists.tuples base r)[j.val]?=some xs := by
      rw [List.getElem?_eq_getElem j.isLt]
      simpa only [List.get_eq_getElem] using congrArg some hj
    rw [hget]
    rfl

/-- All three independently generated dictionaries use the same actual tuple
index, including collisions of the native integer keys. -/
theorem triple_lookup {A : Type*} (base : List A) (r : ℕ) (xs : List A)
    (hx : xs∈RadixKeyLists.tuples base r) (raw word group : A→ℤ) (p R F : ℕ) :
    ∃ j : ℕ, j<base.length^r ∧
      dictionary (base.map raw) p r j=Radix.positionalHash (p : ℤ) raw xs ∧
      dictionary (base.map word) R r j=Radix.positionalHash (R : ℤ) word xs ∧
      dictionary (base.map group) F r j=Radix.positionalHash (F : ℤ) group xs := by
  obtain ⟨j,hj,h⟩ := tuple_lookup base r xs hx
  exact ⟨j,hj,h raw p,h word R,h group F⟩

end ThreeSum.WeightedGlobalTupleDictionaryLookup
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/


