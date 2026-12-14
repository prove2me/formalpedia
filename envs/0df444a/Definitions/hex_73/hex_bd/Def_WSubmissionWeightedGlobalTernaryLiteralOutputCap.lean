-- Prove2me | Definitions.hex_73.hex_bd.Def_WSubmissionWeightedGlobalTernaryLiteralOutputCap
-- name    : WSubmissionWeightedGlobalTernaryLiteralOutputCap
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-14T12:25:31.238963+00:00
-- url     : https://prove2.me/theorems/73bdaefd-9495-5547-89c7-3166e5ccd61d
-- title:
--   W module Submission.Weighted.Global.TernaryLiteralOutputCap
-- statement:
--   Deterministic integer 3SUM in O(n^1.9202794081847461) word-RAM time: a single word-RAM program decides 3SUM on every instance, and for every kappa its running time is O(n^r) with r = 19202794081847461/10^16 on inputs of polynomial magnitude, for all sufficiently large word sizes. The internal threshold is 1920279408184742288378697551909589122/10^36, strictly below the stated rational. mvp593/math 3sum.
-- source:
--   mvp593/math 3sum/publish (Apache-2.0; Wang Jiong-han weighted cache, c0ldzy17/floration ternary construction, Wharton/Bojnal; benchmark Alman-Vassilevska Williams via Anthropic). Lean v4.33.1 native. Internal exponent 1920279408184742288378697551909589122/10^36; mission specialization at 19202794081847461/10^16 by norm_num.

import Definitions.hex_1e.hex_ae.Def_WSubmissionWeightedGlobalBank
import Definitions.hex_3d.hex_8e.Def_WSubmissionWeightedGlobalTernaryPartitionCount
import Definitions.hex_56.hex_c8.Def_WSubmissionThreeSumTernaryCoverFibers
import Mathlib.Tactic
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
/-
Adapted from proof-factory/3sum-bound, commit
8af82141280754b0c46d3dacb926426265da6f99. Apache-2.0.
Global caller migration for weighted caches and the new rational type.
This source is a proof obligation until it has passed Lean checking.
-/

noncomputable section
namespace ThreeSum.WeightedGlobalLiteralOutputCap
open Finset TernaryJointType TernaryCoverLocal TernaryCoverFibers WeightedGlobalPartitionCount

section Finite
variable {E Q K : Type*} [Fintype E] [Fintype Q] [Fintype K]
  [DecidableEq Q] [DecidableEq K] [AddCommGroup K]

theorem literal_output_lower_fiber_bound (output : E → Q) (outputHash : Q → K)
    (left right : E → K) (G τ : ℕ)
    (hfiber : ∀ q : Q, G ≤ (univ.filter fun e => output e = q).card)
    (hadd : ∀ e : E, left e+right e = outputHash (output e))
    (hraw : ∀ a b : K, rawPairCount left right a b ≤ τ) (o : K) :
    G*outputFiberCount outputHash o ≤ Fintype.card K*τ := by
  classical
  have hpartition := card_eq_sum_card_fiberwise
    (s := univ.filter fun e => left e+right e = o)
    (t := univ.filter fun q => outputHash q = o) (f := output)
    (by intro e he; apply mem_filter.mpr; exact ⟨mem_univ _,by rw [← hadd]; exact (mem_filter.mp he).2⟩)
  have hcount : G*outputFiberCount outputHash o ≤ (univ.filter fun e => left e+right e = o).card := by
    rw [hpartition]
    calc
      _ = ∑ _q ∈ univ.filter (fun q => outputHash q = o), G := by simp [outputFiberCount,Nat.mul_comm]
      _ ≤ _ := by
        apply sum_le_sum
        intro q hq
        have heq : ((univ.filter fun e => left e+right e = o).filter fun e => output e = q) =
            univ.filter (fun e => output e = q) := by
          ext e
          simp only [mem_filter,mem_univ,true_and]
          constructor
          · exact fun h => h.2
          · intro he
            refine ⟨?_,he⟩
            rw [hadd,he]
            exact (mem_filter.mp hq).2
        rw [heq]
        exact hfiber q
  rw [← sum_rawPairCount left right o] at hcount
  exact hcount.trans (by simpa using sum_le_sum (fun a (_ : a ∈ (univ : Finset K)) => hraw a (o-a)))
end Finite

section Actual
variable {p : ℕ} [Fact p.Prime]

def actualOutput {t r s : ℕ}
    (e : LocalEdge (t+2*r+3*s) (alphaType t r s) (piType t r s)) :
    {q // q ∈ vertices (t+2*r+3*s) (piType t r s)} := by
  classical
  exact ⟨output e,mem_filter.mpr ⟨mem_univ _,(edge_data e).2.2.1⟩⟩

def actualOutputHash {t r s : ℕ}
    (w : TernaryCoverHashes.Coordinate (Fin (t+2*r+3*s)) → ZMod p)
    (q : {q // q ∈ vertices (t+2*r+3*s) (piType t r s)}) : ZMod p := outputHash w q.val

/-- Actual native output-hash fibers are paid by all original partitions. -/
theorem actual_output_partition_cap (t r s τ : ℕ)
    (w : TernaryCoverHashes.Coordinate (Fin (t+2*r+3*s)) → ZMod p)
    (hraw : ∀ a b : ZMod p,
      rawPairCount (leftHash (α := alphaType t r s) (π := piType t r s) w) (rightHash w) a b ≤ τ)
    (o : ZMod p) :
    partitionGroup r s*outputFiberCount (actualOutputHash w) o ≤ p*τ := by
  classical
  have h := literal_output_lower_fiber_bound
    (actualOutput (t := t) (r := r) (s := s)) (actualOutputHash w)
    (leftHash w) (rightHash w) (partitionGroup r s) τ ?_ (hashes_add w) hraw o
  · simpa using h
  · intro q
    have heq : (univ.filter (fun e => actualOutput e = q)) =
        (univ.filter (fun e : LocalEdge (t+2*r+3*s) (alphaType t r s) (piType t r s) => output e = q.val)) := by
      ext e
      simp [actualOutput,Subtype.ext_iff]
    rw [heq,← Fintype.card_subtype]
    exact output_partitionGroup_lower t r s q.val ((mem_filter.mp q.property).2)

/-- This recovers the full g-exponent output-volume estimate with only a
polynomial loss; no exact uniform-G assumption is required. -/
theorem actual_output_cap (t r s τ : ℕ)
    (w : TernaryCoverHashes.Coordinate (Fin (t+2*r+3*s)) → ZMod p)
    (hraw : ∀ a b : ZMod p,
      rawPairCount (leftHash (α := alphaType t r s) (π := piType t r s) w) (rightHash w) a b ≤ τ)
    (o : ZMod p) :
    (2^(2*r)*3^(3*s))*outputFiberCount (actualOutputHash w) o ≤ partitionLoss r s*p*τ := by
  have hp : 2^(2*r)*3^(3*s) ≤ partitionLoss r s*partitionGroup r s := by
    simpa [partitionLoss,partitionGroup,Nat.mul_assoc] using
      TernaryCoverPartitionLower.partitionCap_le_poly_mul_group r s
  have h := actual_output_partition_cap t r s τ w hraw o
  calc
    _ ≤ (partitionLoss r s*partitionGroup r s)*outputFiberCount (actualOutputHash w) o :=
      Nat.mul_le_mul_right _ hp
    _ = partitionLoss r s*(partitionGroup r s*outputFiberCount (actualOutputHash w) o) := by ring
    _ ≤ partitionLoss r s*(p*τ) := Nat.mul_le_mul_left _ h
    _ = _ := by ring
end Actual
end ThreeSum.WeightedGlobalLiteralOutputCap
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/


