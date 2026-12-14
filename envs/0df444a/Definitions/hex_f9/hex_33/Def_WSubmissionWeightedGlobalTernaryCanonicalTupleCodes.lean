-- Prove2me | Definitions.hex_f9.hex_33.Def_WSubmissionWeightedGlobalTernaryCanonicalTupleCodes
-- name    : WSubmissionWeightedGlobalTernaryCanonicalTupleCodes
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-14T12:29:28.139741+00:00
-- url     : https://prove2.me/theorems/f93329a2-138c-5e2d-9ac3-e0ccb62347b4
-- title:
--   W module Submission.Weighted.Global.TernaryCanonicalTupleCodes
-- statement:
--   Deterministic integer 3SUM in O(n^1.9202794081847461) word-RAM time: a single word-RAM program decides 3SUM on every instance, and for every kappa its running time is O(n^r) with r = 19202794081847461/10^16 on inputs of polynomial magnitude, for all sufficiently large word sizes. The internal threshold is 1920279408184742288378697551909589122/10^36, strictly below the stated rational. mvp593/math 3sum.
-- source:
--   mvp593/math 3sum/publish (Apache-2.0; Wang Jiong-han weighted cache, c0ldzy17/floration ternary construction, Wharton/Bojnal; benchmark Alman-Vassilevska Williams via Anthropic). Lean v4.33.1 native. Internal exponent 1920279408184742288378697551909589122/10^36; mission specialization at 19202794081847461/10^16 by norm_num.

import Definitions.hex_94.hex_b2.Def_WSubmissionThreeSumTernaryBankEnumeration
import Definitions.hex_1e.hex_ae.Def_WSubmissionWeightedGlobalBank
import Definitions.hex_07.hex_6f.Def_WSubmissionWeightedGlobalTernaryTupleWantedLookup
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
/-
Adapted from proof-factory/3sum-bound, commit
8af82141280754b0c46d3dacb926426265da6f99. Apache-2.0.
Global caller migration for weighted caches and the new rational type.
This source is a proof obligation until it has passed Lean checking.
-/

noncomputable section
namespace ThreeSum.WeightedGlobalCanonicalTupleCodes
open TernaryJointType
set_option maxHeartbeats 2000000

theorem word_tuple_code {A : Type*} {L : ℕ} (word : A→TritWord L) (xs : List A) :
    Radix.positionalHash ((4^L : ℕ) : ℤ)
      (fun a => (TernaryCodeSemantics.address (word a) : ℤ)) xs=
      (TernaryAddresses.code (xs.reverse.flatMap (TernaryBankEnumeration.wordList ∘ word)) : ℤ) := by
  induction xs with
  | nil => simp [Radix.positionalHash,TernaryAddresses.code]
  | cons x xs ih =>
    simp only [Radix.positionalHash,List.reverse_cons,List.flatMap_append,List.flatMap_singleton,
      TernaryWantedCanonicalPairs.address_append,TernaryBankEnumeration.wordList_length,ih]
    simp only [Function.comp_apply,TernaryBankEnumeration.wordList_length,TernaryCodeSemantics.address,Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
    ring

theorem canonical_code {A : Type*} {L r : ℕ} (word : A→TritWord L) (xs : Fin r→A) :
    Radix.positionalHash ((4^L : ℕ) : ℤ)
      (fun a => (TernaryCodeSemantics.address (word a) : ℤ)) (List.ofFn xs)=
      (TernaryCodeSemantics.address (WeightedGlobalRepeatedWords.canonical (word ∘ xs)) : ℤ) := by
  rw [word_tuple_code]
  unfold TernaryCodeSemantics.address
  rw [WeightedGlobalRepeatedWords.canonical_wordList]
  congr 2
  simp only [List.map_ofFn,Function.comp_def,← List.flatMap_map,List.map_reverse]

 theorem digit_cast (R : ℕ) {A : Type*} (raw : A→ℕ) (xs : List A) :
    Radix.positionalHash (R : ℤ) (fun a => (raw a : ℤ)) xs=
      ((Nat.ofDigits R (xs.map raw) : ℕ) : ℤ) := by
  calc
    _ = Radix.positionalHash (R : ℤ) (fun a : ℕ => (a : ℤ)) (xs.map raw) :=
      WeightedGlobalNativeTupleWitness.positional_map (R : ℤ) raw (fun a : ℕ => (a : ℤ)) xs
    _ = _ := WeightedGlobalNativeTupleWitness.positional_cast_digits R (xs.map raw)

end ThreeSum.WeightedGlobalCanonicalTupleCodes
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/


