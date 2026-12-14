-- Prove2me | Definitions.hex_47.hex_e7.Def_WSubmissionWeightedGlobalTernaryPhysicalTupleRecords
-- name    : WSubmissionWeightedGlobalTernaryPhysicalTupleRecords
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-14T12:51:47.079607+00:00
-- url     : https://prove2.me/theorems/47e74940-5dc8-56c2-adc9-5e78a8057cc1
-- title:
--   W module Submission.Weighted.Global.TernaryPhysicalTupleRecords
-- statement:
--   Deterministic integer 3SUM in O(n^1.9202794081847461) word-RAM time: a single word-RAM program decides 3SUM on every instance, and for every kappa its running time is O(n^r) with r = 19202794081847461/10^16 on inputs of polynomial magnitude, for all sufficiently large word sizes. The internal threshold is 1920279408184742288378697551909589122/10^36, strictly below the stated rational. mvp593/math 3sum.
-- source:
--   mvp593/math 3sum/publish (Apache-2.0; Wang Jiong-han weighted cache, c0ldzy17/floration ternary construction, Wharton/Bojnal; benchmark Alman-Vassilevska Williams via Anthropic). Lean v4.33.1 native. Internal exponent 1920279408184742288378697551909589122/10^36; mission specialization at 19202794081847461/10^16 by norm_num.

import Definitions.hex_1e.hex_ae.Def_WSubmissionWeightedGlobalBank
import Definitions.hex_14.hex_7c.Def_WSubmissionWeightedGlobalTernaryTupleDictionaryDecode
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
/-
Adapted from proof-factory/3sum-bound, commit
8af82141280754b0c46d3dacb926426265da6f99. Apache-2.0.
Global caller migration for weighted caches and the new rational type.
This source is a proof obligation until it has passed Lean checking.
-/

noncomputable section
namespace ThreeSum.WeightedGlobalPhysicalTupleRecords
open WeightedGlobalTupleDictionaryDecode LightTernarySourceHost
open scoped BigOperators
attribute [local instance] Classical.propDecidable

variable {A : Type*}

/-- Literal source join records, expressed by their original position and
retained local-record tuple. The modulus is the actual prefix modulus. -/
def Record (base : List A) (r M n : ℕ) (input : ℕ→ℤ) (raw : A→ℤ) :=
  {x : Fin n×{xs // xs∈RadixKeyLists.tuples base r} //
    (M : ℤ)∣input x.1.val-Radix.positionalHash (M : ℤ) raw x.2.val}

/-- Decoding is defined on every actual physical source record. -/
def decodeRecord (base : List A) (r M n p : ℕ) (input : ℕ→ℤ) (raw : A→ℤ)
    (x : TernarySourceHostModel.records M n (base.length^r) input
      (dictionary (base.map raw) p r)) :
    Fin n×{xs // xs∈RadixKeyLists.tuples base r} :=
  (⟨x.val.1,((TernarySourceHostModel.mem_records _ _ _ _ _ _).mp x.property).1⟩,
    ⟨decode base r ⟨x.val.2,((TernarySourceHostModel.mem_records _ _ _ _ _ _).mp x.property).2.1⟩,
      decode_mem _ _ _⟩)

theorem decodeRecord_injective (base : List A) (hn : base.Nodup)
    (r M n p : ℕ) (input : ℕ→ℤ) (raw : A→ℤ) :
    Function.Injective (decodeRecord base r M n p input raw) := by
  intro x y he
  apply Subtype.ext
  apply Prod.ext
  · exact congrArg (fun z : Fin n×{xs // xs∈RadixKeyLists.tuples base r} => z.1.val) he
  · have hh := congrArg (fun z : Fin n×{xs // xs∈RadixKeyLists.tuples base r} => z.2.val) he
    exact congrArg Fin.val (decode_injective base hn r hh)

theorem decoded_congruence (base : List A) (r M n p : ℕ) (input : ℕ→ℤ) (raw : A→ℤ)
    (x : TernarySourceHostModel.records M n (base.length^r) input
      (dictionary (base.map raw) p r)) :
    (M : ℤ)∣input x.val.1-Radix.positionalHash (p : ℤ) raw
      (decodeRecord base r M n p input raw x).2.val := by
  have hx := ((TernarySourceHostModel.mem_records _ _ _ _ _ _).mp x.property).2.2
  rw [dictionary_decode base r ⟨x.val.2,
    ((TernarySourceHostModel.mem_records _ _ _ _ _ _).mp x.property).2.1⟩ raw p] at hx
  exact hx

/-- Three separately allocated fields decode to the same physical tuple. -/
theorem decoded_fields (base : List A) (r M n p R F : ℕ) (input : ℕ→ℤ)
    (raw word group : A→ℤ)
    (x : TernarySourceHostModel.records M n (base.length^r) input
      (dictionary (base.map raw) p r)) :
    dictionary (base.map word) R r x.val.2=
      Radix.positionalHash (R : ℤ) word (decodeRecord base r M n p input raw x).2.val ∧
    dictionary (base.map group) F r x.val.2=
      Radix.positionalHash (F : ℤ) group (decodeRecord base r M n p input raw x).2.val := by
  let j : Fin (base.length^r) := ⟨x.val.2,
    ((TernarySourceHostModel.mem_records _ _ _ _ _ _).mp x.property).2.1⟩
  exact ⟨dictionary_decode base r j word R,dictionary_decode base r j group F⟩

end ThreeSum.WeightedGlobalPhysicalTupleRecords
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/


