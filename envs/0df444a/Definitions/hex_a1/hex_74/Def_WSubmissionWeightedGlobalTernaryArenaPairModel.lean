-- Prove2me | Definitions.hex_a1.hex_74.Def_WSubmissionWeightedGlobalTernaryArenaPairModel
-- name    : WSubmissionWeightedGlobalTernaryArenaPairModel
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-14T13:00:27.966981+00:00
-- url     : https://prove2.me/theorems/a1742e59-d895-5b7a-82c9-04b1ee26b100
-- title:
--   W module Submission.Weighted.Global.TernaryArenaPairModel
-- statement:
--   Deterministic integer 3SUM in O(n^1.9202794081847461) word-RAM time: a single word-RAM program decides 3SUM on every instance, and for every kappa its running time is O(n^r) with r = 19202794081847461/10^16 on inputs of polynomial magnitude, for all sufficiently large word sizes. The internal threshold is 1920279408184742288378697551909589122/10^36, strictly below the stated rational. mvp593/math 3sum.
-- source:
--   mvp593/math 3sum/publish (Apache-2.0; Wang Jiong-han weighted cache, c0ldzy17/floration ternary construction, Wharton/Bojnal; benchmark Alman-Vassilevska Williams via Anthropic). Lean v4.33.1 native. Internal exponent 1920279408184742288378697551909589122/10^36; mission specialization at 19202794081847461/10^16 by norm_num.

import Definitions.hex_1e.hex_ae.Def_WSubmissionWeightedGlobalBank
import Definitions.hex_ac.hex_93.Def_WSubmissionWeightedGlobalTernaryArenaSourceModel
import Definitions.hex_29.hex_17.Def_WSubmissionWeightedGlobalTernaryArenaQueryNative
import Definitions.hex_d1.hex_b4.Def_WSubmissionWeightedGlobalTernaryNativePairMoments
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
/-
Adapted from proof-factory/3sum-bound, commit
8af82141280754b0c46d3dacb926426265da6f99. Apache-2.0.
Global caller migration for weighted caches and the new rational type.
This source is a proof obligation until it has passed Lean checking.
-/

noncomputable section
namespace ThreeSum.WeightedGlobalArenaPairModel
open Finset TernaryJointType WeightedGlobalLocalParameters WeightedGlobalCoverGoodMaps WeightedGlobalArenaSourceSetup
open WeightedGlobalNativePairMoments WeightedGlobalArenaSourceModel TernaryCoverLocal
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 3000000
variable {p m F r : ℕ} [Fact p.Prime]
variable (maps : Fin F→Weight m p) (τ cap : ℕ) (localQ : WeightedGlobalGoodOutputCatalog.Output m) (I : Input)

abbrev Host := setup (r := r) maps τ cap localQ I

variable {maps τ cap localQ I}

theorem left_mem {i : ℕ} (x : Pair (Host (r := r) maps τ cap localQ I) i) :
    x.val.1∈(source (r := r) maps cap I false).records := by
  exact (mem_filter.mp (mem_product.mp (mem_filter.mp x.property).1).1).1

theorem right_mem {i : ℕ} (x : Pair (Host (r := r) maps τ cap localQ I) i) :
    x.val.2∈(source (r := r) maps cap I true).records := by
  exact (mem_filter.mp (mem_product.mp (mem_filter.mp x.property).1).2).1

def leftIndex {i : ℕ} (x : Pair (Host (r := r) maps τ cap localQ I) i) :
    Index (r := r) maps cap false :=
  ⟨x.val.1.2,by
    have hh := ((TernarySourceHostModel.mem_records _ _ _ _ _ _).mp (left_mem x)).2.1
    simpa only [source,TernarySourceExecutionFactory.Setup.records,LightTernarySourceHost.size,
      List.length_map] using hh⟩

def rightIndex {i : ℕ} (x : Pair (Host (r := r) maps τ cap localQ I) i) :
    Index (r := r) maps cap true :=
  ⟨x.val.2.2,by
    have hh := ((TernarySourceHostModel.mem_records _ _ _ _ _ _).mp (right_mem x)).2.1
    simpa only [source,TernarySourceExecutionFactory.Setup.records,LightTernarySourceHost.size,
      List.length_map] using hh⟩

def outputBlock {i : ℕ} (hi : i<(Host (r := r) maps τ cap localQ I).front.count) :=
  WeightedGlobalArenaQueryModel.block maps τ I.targets I.positions I.requesterCount (⟨i,hi⟩)

theorem left_occurrence {i : ℕ} (hi : i<(Host (r := r) maps τ cap localQ I).front.count)
    (x : Pair (Host (r := r) maps τ cap localQ I) i) :
    (fun t => (WeightedGlobalCanonicalSourceBank.block false maps cap (leftIndex x) t).1)=
      (fun t => (outputBlock (maps := maps) (τ := τ) (cap := cap) (localQ := localQ) (I := I) hi t).1) := by
  apply WeightedGlobalNativeBlockPairs.occurrenceCode_injective
  have hg := (mem_filter.mp (mem_product.mp (mem_filter.mp x.property).1).1).2
  rw [←group_spec maps cap I false (leftIndex x)]
  change (source (r := r) maps cap I false).group x.val.1.2=_
  change (source (r := r) maps cap I false).group x.val.1.2=
    (TernaryWantedBatchIndex.get (entries (r := r) maps τ I) i).2.2 at hg
  rw [hg]
  exact WeightedGlobalArenaQueryModel.group_code maps τ I.targets I.positions I.requesterCount ⟨i,hi⟩

theorem right_occurrence {i : ℕ} (hi : i<(Host (r := r) maps τ cap localQ I).front.count)
    (x : Pair (Host (r := r) maps τ cap localQ I) i) :
    (fun t => (WeightedGlobalCanonicalSourceBank.block true maps cap (rightIndex x) t).1)=
      (fun t => (outputBlock (maps := maps) (τ := τ) (cap := cap) (localQ := localQ) (I := I) hi t).1) := by
  apply WeightedGlobalNativeBlockPairs.occurrenceCode_injective
  have hg := (mem_filter.mp (mem_product.mp (mem_filter.mp x.property).1).2).2
  rw [←group_spec maps cap I true (rightIndex x)]
  change (source (r := r) maps cap I true).group x.val.2.2=_
  change (source (r := r) maps cap I true).group x.val.2.2=
    (TernaryWantedBatchIndex.get (entries (r := r) maps τ I) i).2.2 at hg
  rw [hg]
  exact WeightedGlobalArenaQueryModel.group_code maps τ I.targets I.positions I.requesterCount ⟨i,hi⟩

theorem block_adds {i : ℕ} (hi : i<(Host (r := r) maps τ cap localQ I).front.count)
    (x : Pair (Host (r := r) maps τ cap localQ I) i) :
    TernaryConvolution.Adds
      (WeightedGlobalCanonicalSourceBank.word false maps cap (leftIndex x))
      (WeightedGlobalCanonicalSourceBank.word true maps cap (rightIndex x))
      (WeightedGlobalArenaQueryModel.word maps τ I.targets I.positions I.requesterCount ⟨i,hi⟩) := by
  have hh := (mem_filter.mp x.property).2
  change TernaryConvolution.Adds
    ((WeightedBankCanonical.enumeration (N m r) (cut m r)).word ((source (r := r) maps cap I false).key (leftIndex x).val))
    ((WeightedBankCanonical.enumeration (N m r) (cut m r)).word ((source (r := r) maps cap I true).key (rightIndex x).val))
    ((Host (r := r) maps τ cap localQ I).front.Q i) at hh
  rw [word_spec maps cap I false (leftIndex x),word_spec maps cap I true (rightIndex x),
    WeightedGlobalArenaQueryModel.setup_Q hi] at hh
  exact hh

def edge {i : ℕ} (hi : i<(Host (r := r) maps τ cap localQ I).front.count)
    (x : Pair (Host (r := r) maps τ cap localQ I) i) : Fin r→ActualEdge m :=
  WeightedGlobalNativeBlockPairs.edges
    (fun t => (WeightedGlobalCanonicalSourceBank.block false maps cap (leftIndex x) t).2)
    (fun t => (WeightedGlobalCanonicalSourceBank.block true maps cap (rightIndex x) t).2)
    (fun t => (outputBlock (maps := maps) (τ := τ) (cap := cap) (localQ := localQ) (I := I) hi t).2)
    (block_adds hi x)


theorem left_hash {i : ℕ} (hi : i<(Host (r := r) maps τ cap localQ I).front.count)
    (x : Pair (Host (r := r) maps τ cap localQ I) i) (t : Fin r) :
    WeightedGlobalCanonicalSourceBank.nativeRow false maps cap (leftIndex x) t=
      leftHash (maps (outputBlock (maps := maps) (τ := τ) (cap := cap) (localQ := localQ) (I := I) hi t).1)
        (edge hi x t) := by
  have ho := congrFun (left_occurrence hi x) t
  change TernaryCoverHashes.linearHash
    (TernaryCoverHashes.leftVector (fieldWord p (WeightedGlobalCanonicalSourceBank.block false maps cap (leftIndex x) t).2.val))
    (maps (WeightedGlobalCanonicalSourceBank.block false maps cap (leftIndex x) t).1)=_
  rw [ho]
  rfl

theorem right_hash {i : ℕ} (hi : i<(Host (r := r) maps τ cap localQ I).front.count)
    (x : Pair (Host (r := r) maps τ cap localQ I) i) (t : Fin r) :
    WeightedGlobalCanonicalSourceBank.nativeRow true maps cap (rightIndex x) t=
      rightHash (maps (outputBlock (maps := maps) (τ := τ) (cap := cap) (localQ := localQ) (I := I) hi t).1)
        (edge hi x t) := by
  have ho := congrFun (right_occurrence hi x) t
  change TernaryCoverHashes.linearHash
    (TernaryCoverHashes.rightVector (fieldWord p (WeightedGlobalCanonicalSourceBank.block true maps cap (rightIndex x) t).2.val))
    (maps (WeightedGlobalCanonicalSourceBank.block true maps cap (rightIndex x) t).1)=_
  rw [ho]
  rfl

theorem pair_encoding_injective {i : ℕ}
    (hi : i<(Host (r := r) maps τ cap localQ I).front.count) :
    Function.Injective (fun x : Pair (Host (r := r) maps τ cap localQ I) i =>
      ((x.val.1.1,x.val.2.1),edge hi x)) := by
  intro x y he
  have heB := congrArg (fun z : (ℕ×ℕ)×(Fin r→ActualEdge m) => z.1.1) he
  have heC := congrArg (fun z : (ℕ×ℕ)×(Fin r→ActualEdge m) => z.1.2) he
  have heE := congrArg (fun z : (ℕ×ℕ)×(Fin r→ActualEdge m) => z.2) he
  have hl : leftIndex x=leftIndex y := by
    apply WeightedGlobalCanonicalSourceBank.block_injective false maps cap
    funext t
    apply Prod.ext
    · exact (congrFun (left_occurrence hi x) t).trans (congrFun (left_occurrence hi y) t).symm
    · apply Subtype.ext
      exact congrArg left (congrFun heE t)
  have hr : rightIndex x=rightIndex y := by
    apply WeightedGlobalCanonicalSourceBank.block_injective true maps cap
    funext t
    apply Prod.ext
    · exact (congrFun (right_occurrence hi x) t).trans (congrFun (right_occurrence hi y) t).symm
    · apply Subtype.ext
      exact congrArg right (congrFun heE t)
  apply Subtype.ext
  exact Prod.ext (Prod.ext heB (congrArg Fin.val hl)) (Prod.ext heC (congrArg Fin.val hr))


theorem original_hash_sum {i : ℕ} (hi : i<(Host (r := r) maps τ cap localQ I).front.count)
    (x : Pair (Host (r := r) maps τ cap localQ I) i)
    (B C O : ℕ→Fin r→ZMod p)
    (hB : ∀ j<I.nB, I.leftInput j=(TernaryExtensionEncoding.coefficientCode (B j) : ℤ))
    (hC : ∀ j<I.nC, I.rightInput j=(TernaryExtensionEncoding.coefficientCode (C j) : ℤ))
    (hO : ∀ j<I.requesterCount, I.targets j=(TernaryExtensionEncoding.coefficientCode (O j) : ℤ)) :
    B x.val.1.1+C x.val.2.1=
      O (WeightedGlobalArenaQueryModel.descriptor maps τ I.targets I.positions I.requesterCount ⟨i,hi⟩).1 := by
  obtain ⟨jL,hjL,hL⟩ := WeightedGlobalArenaSourceModel.original_rows maps cap I false B hB _ (left_mem x)
  obtain ⟨jR,hjR,hR⟩ := WeightedGlobalArenaSourceModel.original_rows maps cap I true C hC _ (right_mem x)
  have heL : jL=leftIndex x := Fin.ext hjL
  have heR : jR=rightIndex x := Fin.ext hjR
  rw [heL] at hL
  rw [heR] at hR
  have ho := WeightedGlobalArenaQueryModel.target_row maps τ I.targets I.positions I.requesterCount ⟨i,hi⟩
    (O (WeightedGlobalArenaQueryModel.descriptor maps τ I.targets I.positions I.requesterCount ⟨i,hi⟩).1)
    (hO _ (WeightedGlobalArenaQueryModel.descriptor_spec maps τ I.targets I.positions I.requesterCount ⟨i,hi⟩).1)
  rw [hL,hR,←ho]
  funext t
  change WeightedGlobalCanonicalSourceBank.nativeRow false maps cap (leftIndex x) t+
    WeightedGlobalCanonicalSourceBank.nativeRow true maps cap (rightIndex x) t=_
  rw [left_hash hi x t,right_hash hi x t,TernaryCoverLocal.hashes_add]
  rfl

end ThreeSum.WeightedGlobalArenaPairModel
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/


