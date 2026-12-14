-- Prove2me | Definitions.hex_0d.hex_eb.Def_WSubmissionThreeSumMaskUnion
-- name    : WSubmissionThreeSumMaskUnion
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-14T14:43:12.55131+00:00
-- url     : https://prove2.me/theorems/0deb97b1-acb5-5257-9ce0-ca8aa00cb1f4
-- title:
--   W module Submission.ThreeSum.MaskUnion
-- statement:
--   Deterministic integer 3SUM in O(n^1.9202794081847461) word-RAM time: a single word-RAM program decides 3SUM on every instance, and for every kappa its running time is O(n^r) with r = 19202794081847461/10^16 on inputs of polynomial magnitude, for all sufficiently large word sizes. The internal threshold is 1920279408184742288378697551909589122/10^36, strictly below the stated rational. mvp593/math 3sum.
-- source:
--   mvp593/math 3sum/publish (Apache-2.0; Wang Jiong-han weighted cache, c0ldzy17/floration ternary construction, Wharton/Bojnal; benchmark Alman-Vassilevska Williams via Anthropic). Lean v4.33.1 native. Internal exponent 1920279408184742288378697551909589122/10^36; mission specialization at 19202794081847461/10^16 by norm_num.

import Definitions.hex_0a.hex_2f.Def_WSubmissionThreeSumBoxStages
import Definitions.hex_6c.hex_fd.Def_WSubmissionThreeSumMaskDifference
import Definitions.hex_d9.hex_25.Def_WSubmissionThreeSumSubsetAddress
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

/-! # Exact width-scan invariants for general mask union -/

namespace ThreeSum.MaskUnion

open Finset ThreeSum.SubsetAddress

/-- Bits of `B` below the scan position have been added to `A`. -/
def scanSet {W : ℕ} (A B : Finset (Fin W)) (j : ℕ) : Finset (Fin W) :=
  A ∪ (B ∩ BoxStages.initialCoords W j)

@[simp] theorem scanSet_zero {W : ℕ} (A B : Finset (Fin W)) : scanSet A B 0 = A := by
  simp [scanSet]

@[simp] theorem scanSet_all {W : ℕ} (A B : Finset (Fin W)) : scanSet A B W = A ∪ B := by
  simp [scanSet]

theorem scanSet_succ_mem {W j : ℕ} (A B : Finset (Fin W)) (hj : j < W)
    (hb : (⟨j,hj⟩ : Fin W) ∈ B) :
    scanSet A B (j+1) = insert ⟨j,hj⟩ (scanSet A B j) := by
  rw [scanSet,BoxStages.prefix_succ hj]
  change A ∪ (B ∩ insert ⟨j,hj⟩ (BoxStages.initialCoords W j)) = _
  rw [Finset.inter_insert_of_mem hb,Finset.union_insert]
  rfl

theorem scanSet_succ_notMem {W j : ℕ} (A B : Finset (Fin W)) (hj : j < W)
    (hb : (⟨j,hj⟩ : Fin W) ∉ B) : scanSet A B (j+1) = scanSet A B j := by
  rw [scanSet,BoxStages.prefix_succ hj]
  change A ∪ (B ∩ insert ⟨j,hj⟩ (BoxStages.initialCoords W j)) = _
  rw [Finset.inter_insert_of_notMem hb]
  rfl

theorem current_mem_iff {W j : ℕ} (A B : Finset (Fin W)) (hj : j < W) :
    (⟨j,hj⟩ : Fin W) ∈ scanSet A B j ↔ (⟨j,hj⟩ : Fin W) ∈ A := by
  simp [scanSet,BoxStages.mem_prefix]

theorem scanSet_succ_already {W j : ℕ} (A B : Finset (Fin W)) (hj : j < W)
    (hb : (⟨j,hj⟩ : Fin W) ∈ B) (ha : (⟨j,hj⟩ : Fin W) ∈ A) :
    scanSet A B (j+1) = scanSet A B j := by
  rw [scanSet_succ_mem A B hj hb]
  exact Finset.insert_eq_of_mem ((current_mem_iff A B hj).mpr ha)

theorem scanSet_card_succ_new {W j : ℕ} (A B : Finset (Fin W)) (hj : j < W)
    (hb : (⟨j,hj⟩ : Fin W) ∈ B) (ha : (⟨j,hj⟩ : Fin W) ∉ A) :
    (scanSet A B (j+1)).card = (scanSet A B j).card+1 := by
  rw [scanSet_succ_mem A B hj hb,Finset.card_insert_of_notMem]
  exact fun h => ha ((current_mem_iff A B hj).mp h)

theorem scanSet_mask_succ_new {W j : ℕ} (A B : Finset (Fin W)) (hj : j < W)
    (hb : (⟨j,hj⟩ : Fin W) ∈ B) (ha : (⟨j,hj⟩ : Fin W) ∉ A) :
    subsetMask (scanSet A B (j+1)) = subsetMask (scanSet A B j)+2^j := by
  have hn : (⟨j,hj⟩ : Fin W) ∉ scanSet A B j := fun h => ha ((current_mem_iff A B hj).mp h)
  rw [scanSet_succ_mem A B hj hb,MaskDifference.subsetMask_sum,Finset.sum_insert hn,
    MaskDifference.subsetMask_sum]
  exact Nat.add_comm _ _

end ThreeSum.MaskUnion
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/


