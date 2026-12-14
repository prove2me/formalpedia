-- Prove2me | Definitions.hex_07.hex_6f.Def_WSubmissionWeightedGlobalTernaryTupleWantedLookup
-- name    : WSubmissionWeightedGlobalTernaryTupleWantedLookup
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-14T12:28:57.446089+00:00
-- url     : https://prove2.me/theorems/076ff425-e9d6-5291-b93a-ebe467c214f5
-- title:
--   W module Submission.Weighted.Global.TernaryTupleWantedLookup
-- statement:
--   Deterministic integer 3SUM in O(n^1.9202794081847461) word-RAM time: a single word-RAM program decides 3SUM on every instance, and for every kappa its running time is O(n^r) with r = 19202794081847461/10^16 on inputs of polynomial magnitude, for all sufficiently large word sizes. The internal threshold is 1920279408184742288378697551909589122/10^36, strictly below the stated rational. mvp593/math 3sum.
-- source:
--   mvp593/math 3sum/publish (Apache-2.0; Wang Jiong-han weighted cache, c0ldzy17/floration ternary construction, Wharton/Bojnal; benchmark Alman-Vassilevska Williams via Anthropic). Lean v4.33.1 native. Internal exponent 1920279408184742288378697551909589122/10^36; mission specialization at 19202794081847461/10^16 by norm_num.

import Definitions.hex_1e.hex_ae.Def_WSubmissionWeightedGlobalBank
import Definitions.hex_d5.hex_47.Def_WSubmissionWeightedGlobalTernaryTupleDictionaryLookup
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
/-
Adapted from proof-factory/3sum-bound, commit
8af82141280754b0c46d3dacb926426265da6f99. Apache-2.0.
Global caller migration for weighted caches and the new rational type.
This source is a proof obligation until it has passed Lean checking.
-/

noncomputable section
namespace ThreeSum.WeightedGlobalTupleWantedLookup
open TernaryWantedLittleEndian
set_option maxHeartbeats 2000000

theorem encode_digits (digits : List ℕ) (R : ℕ) (is : List ℕ) (code scale : ℕ) :
    encode digits R code scale is=code+scale*Nat.ofDigits R (is.map (fun i => digits.getD i 0)) := by
  induction is generalizing code scale with
  | nil => simp [encode,Nat.ofDigits]
  | cons i is ih =>
    rw [encode,ih]
    simp only [List.map_cons,Nat.ofDigits]
    norm_cast
    ring

theorem indexed_tuple {A : Type*} (base : List A) (xs : List A)
    (hx : ∀ x∈xs, x∈base) :
    ∃ is : List ℕ, is.length=xs.length ∧ (∀ i∈is, i<base.length) ∧
      ∀ (B : Type*) (raw : A→B) (fallback : B),
        is.map (fun i => (base.map raw).getD i fallback)=xs.map raw := by
  induction xs with
  | nil => exact ⟨[],rfl,by simp,by intros; rfl⟩
  | cons x xs ih =>
    obtain ⟨i,hi⟩ := List.mem_iff_get.mp (hx x (by simp))
    obtain ⟨is,hlen,hvalid,hmap⟩ := ih (fun y hy => hx y (by simp [hy]))
    refine ⟨i.val::is,by simpa using hlen,?_,?_⟩
    · intro j hj
      rcases List.mem_cons.mp hj with rfl|hj
      · exact i.isLt
      · exact hvalid j hj
    · intro B raw fallback
      simp only [List.map_cons,hmap B raw fallback]
      congr 1
      simp only [List.getD,List.getElem?_map,List.getElem?_eq_getElem i.isLt,
        Option.map_some,Option.getD_some]
      simpa only [List.get_eq_getElem] using congrArg raw hi

/-- A retained output tuple is really traversed by the literal wanted DFS.
The returned word and bank IDs use exactly the aligned local array indices. -/
theorem wanted_lookup {A : Type*} (base xs : List A) (r : ℕ)
    (hx : xs∈RadixKeyLists.tuples base r) (p : ℕ) (hp : p≠0)
    (raw : A→ℤ) (word group : A→ℕ) (R F : ℕ) (x : ℤ)
    (hdiv : (p : ℤ)^r∣x-Radix.positionalHash (p : ℤ) raw xs) :
    (Nat.ofDigits R (xs.map word),Nat.ofDigits F (xs.map group))∈
      wantedCodes (p : ℤ) (base.map raw) (base.map word) (base.map group) r x R F 0 1 0 1 := by
  obtain ⟨hlen,hmem⟩ := (RadixKeyLists.mem_tuples _ _ _).mp hx
  obtain ⟨is,hi,hvalid,hmap⟩ := indexed_tuple base xs hmem
  apply (mem_wantedCodes (by exact_mod_cast hp) _ _ _ _ _ _ _ _ _ _ _ _ _).mpr
  refine ⟨is,hi.trans hlen,?_,?_,?_,?_⟩
  · simpa only [List.length_map] using hvalid
  · have he : Radix.positionalHash (p : ℤ) (fun i => (base.map raw).getD i 0) is=
        Radix.positionalHash (p : ℤ) raw xs := by
      calc
        _ = Radix.positionalHash (p : ℤ) id (is.map (fun i => (base.map raw).getD i 0)) :=
          WeightedGlobalNativeTupleWitness.positional_map _ _ id _
        _ = Radix.positionalHash (p : ℤ) id (xs.map raw) := congrArg _ (hmap ℤ raw 0)
        _ = _ := (WeightedGlobalNativeTupleWitness.positional_map _ raw id _).symm
    simpa only [he] using hdiv
  · simp only [encode_digits,zero_add,one_mul]
    exact congrArg (Nat.ofDigits R) (hmap ℕ word 0)
  · simp only [encode_digits,zero_add,one_mul]
    exact congrArg (Nat.ofDigits F) (hmap ℕ group 0)

end ThreeSum.WeightedGlobalTupleWantedLookup
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/


