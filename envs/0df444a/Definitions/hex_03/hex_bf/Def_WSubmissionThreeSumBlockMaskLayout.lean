-- Prove2me | Definitions.hex_03.hex_bf.Def_WSubmissionThreeSumBlockMaskLayout
-- name    : WSubmissionThreeSumBlockMaskLayout
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-14T14:55:36.291952+00:00
-- url     : https://prove2.me/theorems/03bf2563-0eb7-55b9-9b4d-6927106dfb61
-- title:
--   W module Submission.ThreeSum.BlockMaskLayout
-- statement:
--   Deterministic integer 3SUM in O(n^1.9202794081847461) word-RAM time: a single word-RAM program decides 3SUM on every instance, and for every kappa its running time is O(n^r) with r = 19202794081847461/10^16 on inputs of polynomial magnitude, for all sufficiently large word sizes. The internal threshold is 1920279408184742288378697551909589122/10^36, strictly below the stated rational. mvp593/math 3sum.
-- source:
--   mvp593/math 3sum/publish (Apache-2.0; Wang Jiong-han weighted cache, c0ldzy17/floration ternary construction, Wharton/Bojnal; benchmark Alman-Vassilevska Williams via Anthropic). Lean v4.33.1 native. Internal exponent 1920279408184742288378697551909589122/10^36; mission specialization at 19202794081847461/10^16 by norm_num.

import Definitions.hex_a6.hex_36.Def_WSubmissionThreeSumBlockIndexedQuery
import Definitions.hex_6c.hex_fd.Def_WSubmissionThreeSumMaskDifference
import Definitions.hex_d9.hex_25.Def_WSubmissionThreeSumSubsetAddress
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

/-! # Exact row-major mask packing and prefix scan invariants -/

namespace ThreeSum.BlockMaskLayout

open Finset BlockRows BlockIndex ThreeSum.SubsetAddress
open scoped BigOperators

def rowMask {J L : ℕ} (rows : Fin J → Finset (Fin L)) (i : Fin J) : ℕ :=
  2^(i.val*L)*subsetMask (rows i)

def prefixMask {J L : ℕ} (rows : Fin J → Finset (Fin L)) (k : ℕ) : ℕ :=
  subsetMask (indexSet (join (prefixIndices J k) rows))

theorem mask_join {J L : ℕ} (I : Finset (Fin J)) (rows : Fin J → Finset (Fin L)) :
    subsetMask (indexSet (join I rows)) = ∑ i ∈ I, rowMask rows i := by
  rw [MaskDifference.subsetMask_sum]
  unfold indexSet
  rw [Finset.sum_map]
  unfold join
  rw [Finset.sum_sigma]
  apply Finset.sum_congr rfl
  intro i hi
  simp only [Equiv.toEmbedding_apply,coordEquiv_val,pow_add,rowMask,
    MaskDifference.subsetMask_sum,Finset.mul_sum]

theorem prefixMask_eq_sum {J L : ℕ} (rows : Fin J → Finset (Fin L)) (k : ℕ) :
    prefixMask rows k = ∑ i ∈ prefixIndices J k, rowMask rows i := mask_join _ _

@[simp] theorem prefixMask_zero {J L : ℕ} (rows : Fin J → Finset (Fin L)) :
    prefixMask rows 0 = 0 := by
  rw [prefixMask_eq_sum]
  simp [prefixIndices]

theorem prefixIndices_succ {J k : ℕ} (hk : k < J) :
    prefixIndices J (k+1) = insert ⟨k,hk⟩ (prefixIndices J k) := by
  ext i
  simp only [mem_prefixIndices,Finset.mem_insert,Fin.ext_iff]
  omega

theorem prefixMask_succ {J L k : ℕ} (rows : Fin J → Finset (Fin L)) (hk : k < J) :
    prefixMask rows (k+1) = prefixMask rows k+rowMask rows ⟨k,hk⟩ := by
  rw [prefixMask_eq_sum,prefixIndices_succ hk,Finset.sum_insert (by simp),prefixMask_eq_sum]
  exact Nat.add_comm _ _

@[simp] theorem prefixMask_all {J L : ℕ} (rows : Fin J → Finset (Fin L)) :
    prefixMask rows J = subsetMask (indexSet (flat rows)) := by
  have he : prefixIndices J J = univ := by
    ext i
    simp only [mem_prefixIndices,Finset.mem_univ,iff_true]
    exact i.isLt
  simp only [prefixMask,he,flat]

theorem prefixMask_lt {J L : ℕ} (rows : Fin J → Finset (Fin L)) (k : ℕ) :
    prefixMask rows k < 2^(J*L) := (subsetMask_isMask _).1

theorem rowMask_lt {J L : ℕ} (rows : Fin J → Finset (Fin L)) (i : Fin J) :
    rowMask rows i < 2^(J*L) := by
  have he : prefixMask rows (i.val+1) = prefixMask rows i.val+rowMask rows i :=
    prefixMask_succ rows i.isLt
  have hb := prefixMask_lt rows (i.val+1)
  omega

def rawMasks {J L : ℕ} (rows : Fin J → Finset (Fin L)) : List ℕ :=
  List.ofFn (fun i => subsetMask (rows i))

def packedMasks {J L : ℕ} (rows : Fin J → Finset (Fin L)) : List ℕ := List.ofFn (rowMask rows)

@[simp] theorem rawMasks_length {J L : ℕ} (rows : Fin J → Finset (Fin L)) :
    (rawMasks rows).length = J := by simp [rawMasks]

@[simp] theorem packedMasks_length {J L : ℕ} (rows : Fin J → Finset (Fin L)) :
    (packedMasks rows).length = J := by simp [packedMasks]

theorem packedMasks_take_succ {J L j : ℕ} (rows : Fin J → Finset (Fin L)) (hj : j < J) :
    (packedMasks rows).take (j+1) = (packedMasks rows).take j ++ [rowMask rows ⟨j,hj⟩] := by
  rw [List.take_succ_eq_append_getElem (by simpa using hj)]
  simp [packedMasks]

end ThreeSum.BlockMaskLayout
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/


