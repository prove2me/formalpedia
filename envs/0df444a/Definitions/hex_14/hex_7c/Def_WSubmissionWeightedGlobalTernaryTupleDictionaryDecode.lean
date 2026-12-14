-- Prove2me | Definitions.hex_14.hex_7c.Def_WSubmissionWeightedGlobalTernaryTupleDictionaryDecode
-- name    : WSubmissionWeightedGlobalTernaryTupleDictionaryDecode
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-14T12:50:42.438989+00:00
-- url     : https://prove2.me/theorems/147c9fed-2de7-5385-8f64-ce3401b0e0b7
-- title:
--   W module Submission.Weighted.Global.TernaryTupleDictionaryDecode
-- statement:
--   Deterministic integer 3SUM in O(n^1.9202794081847461) word-RAM time: a single word-RAM program decides 3SUM on every instance, and for every kappa its running time is O(n^r) with r = 19202794081847461/10^16 on inputs of polynomial magnitude, for all sufficiently large word sizes. The internal threshold is 1920279408184742288378697551909589122/10^36, strictly below the stated rational. mvp593/math 3sum.
-- source:
--   mvp593/math 3sum/publish (Apache-2.0; Wang Jiong-han weighted cache, c0ldzy17/floration ternary construction, Wharton/Bojnal; benchmark Alman-Vassilevska Williams via Anthropic). Lean v4.33.1 native. Internal exponent 1920279408184742288378697551909589122/10^36; mission specialization at 19202794081847461/10^16 by norm_num.

import Definitions.hex_1e.hex_ae.Def_WSubmissionWeightedGlobalBank
import Definitions.hex_d5.hex_47.Def_WSubmissionWeightedGlobalTernaryTupleDictionaryLookup
import Mathlib.Data.List.NodupEquivFin
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
/-
Adapted from proof-factory/3sum-bound, commit
8af82141280754b0c46d3dacb926426265da6f99. Apache-2.0.
Global caller migration for weighted caches and the new rational type.
This source is a proof obligation until it has passed Lean checking.
-/

noncomputable section
namespace ThreeSum.WeightedGlobalTupleDictionaryDecode
open LightTernarySourceHost

/-- This decoder uses the precise index in the actual product enumeration. -/
def decode {A : Type*} (base : List A) (r : ℕ) (j : Fin (base.length^r)) : List A :=
  (RadixKeyLists.tuples base r).get ⟨j.val,by simpa [RadixKeyLists.tuples_length] using j.isLt⟩

theorem decode_mem {A : Type*} (base : List A) (r : ℕ) (j : Fin (base.length^r)) :
    decode base r j∈RadixKeyLists.tuples base r := List.get_mem _ _

theorem decode_length {A : Type*} (base : List A) (r : ℕ) (j : Fin (base.length^r)) :
    (decode base r j).length=r := (RadixKeyLists.mem_tuples _ _ _).mp (decode_mem _ _ _) |>.1

theorem dictionary_decode {A : Type*} (base : List A) (r : ℕ) (j : Fin (base.length^r))
    (raw : A→ℤ) (p : ℕ) :
    dictionary (base.map raw) p r j.val=Radix.positionalHash (p : ℤ) raw (decode base r j) := by
  unfold dictionary
  rw [RadixKeyLists.values_eq_map]
  simp only [List.getD,List.getElem?_map]
  rw [List.getElem?_eq_getElem (show j.val<(RadixKeyLists.tuples base r).length by
    simpa only [RadixKeyLists.tuples_length] using j.isLt)]
  rfl

/-- Distinct source dictionary positions remain distinct after decoding,
including native hash collisions. -/
theorem decode_injective {A : Type*} (base : List A) (hn : base.Nodup) (r : ℕ) :
    Function.Injective (decode base r) := by
  intro i j he
  apply Fin.ext
  exact congrArg (fun t : Fin (RadixKeyLists.tuples base r).length => t.val)
    ((RadixKeyLists.tuples_nodup base hn r).injective_get he)

/-- Every retained tuple has one exact physical dictionary position. -/
def equiv {A : Type*} (base : List A) (hn : base.Nodup) (r : ℕ) :
    Fin (base.length^r) ≃ {xs // xs∈RadixKeyLists.tuples base r} := by
  classical
  exact (finCongr (RadixKeyLists.tuples_length base r).symm).trans
    ((RadixKeyLists.tuples_nodup base hn r).getEquiv _)

@[simp] theorem equiv_val {A : Type*} (base : List A) (hn : base.Nodup) (r : ℕ)
    (j : Fin (base.length^r)) : (equiv base hn r j).val=decode base r j := rfl

end ThreeSum.WeightedGlobalTupleDictionaryDecode
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/


