-- Prove2me | Definitions.hex_01.hex_64.Def_WSubmissionWeightedGlobalTernaryNativeTupleWitness
-- name    : WSubmissionWeightedGlobalTernaryNativeTupleWitness
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-14T12:27:09.726477+00:00
-- url     : https://prove2.me/theorems/01645c57-30fa-5060-8f66-2b1c73cb5185
-- title:
--   W module Submission.Weighted.Global.TernaryNativeTupleWitness
-- statement:
--   Deterministic integer 3SUM in O(n^1.9202794081847461) word-RAM time: a single word-RAM program decides 3SUM on every instance, and for every kappa its running time is O(n^r) with r = 19202794081847461/10^16 on inputs of polynomial magnitude, for all sufficiently large word sizes. The internal threshold is 1920279408184742288378697551909589122/10^36, strictly below the stated rational. mvp593/math 3sum.
-- source:
--   mvp593/math 3sum/publish (Apache-2.0; Wang Jiong-han weighted cache, c0ldzy17/floration ternary construction, Wharton/Bojnal; benchmark Alman-Vassilevska Williams via Anthropic). Lean v4.33.1 native. Internal exponent 1920279408184742288378697551909589122/10^36; mission specialization at 19202794081847461/10^16 by norm_num.

import Definitions.hex_1e.hex_ae.Def_WSubmissionWeightedGlobalBank
import Definitions.hex_d8.hex_b3.Def_WSubmissionWeightedGlobalTernaryRepeatedWords
import Definitions.hex_06.hex_07.Def_WSubmissionWeightedGlobalTernaryGoodOutputCatalog
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
/-
Adapted from proof-factory/3sum-bound, commit
8af82141280754b0c46d3dacb926426265da6f99. Apache-2.0.
Global caller migration for weighted caches and the new rational type.
This source is a proof obligation until it has passed Lean checking.
-/

noncomputable section
namespace ThreeSum.WeightedGlobalNativeTupleWitness
open Finset TernaryJointType WeightedGlobalLocalParameters TernaryCoverLocal WeightedGlobalCoverGoodMaps
open WeightedGlobalNativeCoverWitness TernaryExtensionEncoding TernaryFixedDictionaries
open scoped BigOperators
variable {p m : ℕ} [Fact p.Prime]
set_option maxHeartbeats 3000000

theorem positional_map {A B : Type*} (p : ℤ) (f : A → B) (g : B → ℤ) (xs : List A) :
    Radix.positionalHash p (g ∘ f) xs=Radix.positionalHash p g (xs.map f) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [Radix.positionalHash,ih]

theorem positional_cast_digits (p : ℕ) (xs : List ℕ) :
    Radix.positionalHash (p : ℤ) (fun a : ℕ => (a : ℤ)) xs=((Nat.ofDigits p xs : ℕ) : ℤ) := by
  induction xs with
  | nil => simp [Radix.positionalHash,Nat.ofDigits]
  | cons x xs ih => simp [Radix.positionalHash,Nat.ofDigits,ih,add_comm,mul_comm]

theorem positional_ofFn {A : Type*} {r : ℕ} (xs : Fin r → A) (raw : A → ℤ)
    (v : Fin r → ZMod p) (hraw : ∀ i, raw (xs i)=(v i).val) :
    Radix.positionalHash (p : ℤ) raw (List.ofFn xs)=(coefficientCode v : ℤ) := by
  have h1 : (List.ofFn xs).map raw=List.ofFn (fun i => ((v i).val : ℤ)) := by
    rw [List.map_ofFn]
    apply List.ofFn_inj.mpr
    funext i
    exact hraw i
  have h2 : (List.ofFn fun i => (v i).val).map (fun a : ℕ => (a : ℤ))=
      List.ofFn (fun i => ((v i).val : ℤ)) := List.map_ofFn
  calc
    _ = Radix.positionalHash (p : ℤ) id ((List.ofFn xs).map raw) := positional_map _ _ _ _
    _ = Radix.positionalHash (p : ℤ) id
        ((List.ofFn fun i => (v i).val).map (fun a : ℕ => (a : ℤ))) := by rw [h1,h2]
    _ = Radix.positionalHash (p : ℤ) (fun a : ℕ => (a : ℤ)) (List.ofFn fun i => (v i).val) :=
      (positional_map _ _ _ _).symm
    _ = _ := positional_cast_digits p _

theorem output_mem_vertices (e : ActualEdge m) : output e∈vertices (fixedLength m) (fixedPi m) := by
  classical
  exact mem_filter.mpr ⟨mem_univ _,(edge_data e).2.2.1⟩

variable {I : Type*} [Fintype I] [DecidableEq I]

theorem tuple_witness (maps : I → Weight m p) (B τ : ℕ)
    (hcover : ∀ a b : ZMod p, ∃ i, WeightedGlobalCoverFrequency.Covers m p B τ (maps i) (a,b))
    {r : ℕ} (a b : Fin r → ZMod p) :
    ∃ occurrence : Fin r → I, ∃ edge : Fin r → ActualEdge m,
      (List.ofFn fun i => leftRecord (occurrence i) (edge i))∈
        RadixKeyLists.tuples (TernaryCanonicalDictionaries.records false maps B) r ∧
      (List.ofFn fun i => rightRecord (occurrence i) (edge i))∈
        RadixKeyLists.tuples (TernaryCanonicalDictionaries.records true maps B) r ∧
      (List.ofFn fun i => (occurrence i, (⟨output (edge i),output_mem_vertices (edge i)⟩ :
        WeightedGlobalGoodOutputCatalog.Output m)))∈
        RadixKeyLists.tuples (WeightedGlobalGoodOutputCatalog.records maps τ) r ∧
      Radix.positionalHash (p : ℤ) (TernaryCanonicalDictionaries.native false maps)
        (List.ofFn fun i => leftRecord (occurrence i) (edge i))=(coefficientCode a : ℤ) ∧
      Radix.positionalHash (p : ℤ) (TernaryCanonicalDictionaries.native true maps)
        (List.ofFn fun i => rightRecord (occurrence i) (edge i))=(coefficientCode b : ℤ) ∧
      Radix.positionalHash (p : ℤ) (WeightedGlobalGoodOutputCatalog.key maps)
        (List.ofFn fun i => (occurrence i, (⟨output (edge i),output_mem_vertices (edge i)⟩ :
          WeightedGlobalGoodOutputCatalog.Output m)))=(coefficientCode (a+b) : ℤ) := by
  classical
  obtain ⟨occ,edge,h⟩ := vector_record_witness maps B τ hcover a b
  refine ⟨occ,edge,?_,?_,?_,?_,?_,?_⟩
  · apply (RadixKeyLists.mem_tuples _ _ _).mpr
    refine ⟨by simp,?_⟩
    intro x hx
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hx
    exact (h i).2.1
  · apply (RadixKeyLists.mem_tuples _ _ _).mpr
    refine ⟨by simp,?_⟩
    intro x hx
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hx
    exact (h i).2.2.1
  · apply (RadixKeyLists.mem_tuples _ _ _).mpr
    refine ⟨by simp,?_⟩
    intro x hx
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hx
    exact (WeightedGlobalGoodOutputCatalog.mem_records maps τ _).mpr (h i).1
  · apply positional_ofFn
    intro i
    simp only [TernaryCanonicalDictionaries.native,Bool.false_eq_true,↓reduceIte,(h i).2.2.2.1]
  · apply positional_ofFn
    intro i
    simp only [TernaryCanonicalDictionaries.native,↓reduceIte,(h i).2.2.2.2.1]
  · apply positional_ofFn
    intro i
    simp only [WeightedGlobalGoodOutputCatalog.key,WeightedGlobalGoodOutputCatalog.native,Prod.fst,Prod.snd]
    rw [(h i).2.2.2.2.2]
    rfl

end ThreeSum.WeightedGlobalNativeTupleWitness
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/


