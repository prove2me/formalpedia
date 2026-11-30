-- Prove2me | solution 1 for ThreeSum.StoredReporting.storedFrontier_eq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-03T11:33:30.27066+00:00
-- url     : https://prove2.me/submissions/1a7dfb1c-bb13-4dc6-92c8-b8313595ceb1

import Definitions.hex_29.hex_ba.Def_Submission_ThreeSum_BlockForced
import Definitions.hex_e7.hex_5f.Def_Submission_ThreeSum_StoredReporting
import Theorems.hex_7f.hex_04.Thm_ThreeSum_StoredReporting_storedQuery_eq_prefixQuery
import Theorems.hex_15.hex_d0.Thm_ThreeSum_Arithmetic_missWeight_zero
import Theorems.hex_60.hex_62.Thm_ThreeSum_BlockEncoding_leftSubset_fromSubsets
import Theorems.hex_76.hex_b9.Thm_ThreeSum_BlockEncoding_rightSubset_fromSubsets
import Theorems.hex_63.hex_12.Thm_ThreeSum_BlockEncoding_row_leftSubset
import Theorems.hex_86.hex_7b.Thm_ThreeSum_BlockEncoding_row_outputSubset
import Theorems.hex_d8.hex_f6.Thm_ThreeSum_BlockEncoding_row_rightSubset
import Theorems.hex_a6.hex_14.Thm_ThreeSum_BlockRows_flat_row
import Theorems.hex_0e.hex_ff.Thm_ThreeSum_BlockRows_mem_flat
import Theorems.hex_31.hex_17.Thm_ThreeSum_BlockRows_mem_join
import Theorems.hex_f2.hex_7f.Thm_ThreeSum_BlockRows_mem_prefixIndices
import Theorems.hex_cd.hex_ac.Thm_ThreeSum_BlockRows_mem_row
import Theorems.hex_66.hex_a2.Thm_ThreeSum_BlockRows_row_flat
import Theorems.hex_dd.hex_00.Thm_ThreeSum_BlockRows_row_inter
import Theorems.hex_b8.hex_60.Thm_ThreeSum_BlockRows_row_join
import Theorems.hex_8f.hex_b4.Thm_ThreeSum_BlockRows_row_sdiff
import Theorems.hex_13.hex_af.Thm_ThreeSum_BlockRows_row_union
import Theorems.hex_17.hex_6e.Thm_ThreeSum_HashFamily_hashMap_apply
import Theorems.hex_3b.hex_ee.Thm_ThreeSum_LayerCounts_mem_edgeSet
import Theorems.hex_56.hex_53.Thm_ThreeSum_LayerCounts_mem_vertices
attribute [local simp] ThreeSum.Arithmetic.missWeight_zero
attribute [local simp] ThreeSum.BlockEncoding.leftSubset_fromSubsets
attribute [local simp] ThreeSum.BlockEncoding.rightSubset_fromSubsets
attribute [local simp] ThreeSum.BlockEncoding.row_leftSubset
attribute [local simp] ThreeSum.BlockEncoding.row_outputSubset
attribute [local simp] ThreeSum.BlockEncoding.row_rightSubset
attribute [local simp] ThreeSum.BlockRows.flat_row
attribute [local simp] ThreeSum.BlockRows.mem_flat
attribute [local simp] ThreeSum.BlockRows.mem_join
attribute [local simp] ThreeSum.BlockRows.mem_prefixIndices
attribute [local simp] ThreeSum.BlockRows.mem_row
attribute [local simp] ThreeSum.BlockRows.row_flat
attribute [local simp] ThreeSum.BlockRows.row_inter
attribute [local simp] ThreeSum.BlockRows.row_join
attribute [local simp] ThreeSum.BlockRows.row_sdiff
attribute [local simp] ThreeSum.BlockRows.row_union
attribute [local simp] ThreeSum.HashFamily.hashMap_apply
attribute [local simp] ThreeSum.LayerCounts.mem_edgeSet
attribute [local simp] ThreeSum.LayerCounts.mem_vertices


namespace ThreeSum.StoredReporting
set_option maxRecDepth 8000
open Finset
open scoped BigOperators
open GlobalEncoding LocalGraph LocalCoverBounds RawIncidences RawReporting RawPrefixCounts
open BlockRows BlockEncoding BlockForced
section Indices
variable {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
  [DecidableEq α] [DecidableEq β] [DecidableEq γ]
private theorem frontier_congr_query {δ : Type*} (children : ℕ → List δ)
    (Q R : ℕ → List δ → ℕ) (k : ℕ)
    (h : ∀ j ≤ k, ∀ pre, Q j pre = R j pre) :
    Reporting.frontier children Q k = Reporting.frontier children R k := by
  induction k with
  | zero => simp only [Reporting.frontier, h 0 le_rfl []]
  | succ k ih =>
    simp only [Reporting.frontier]
    rw [ih (fun j hj pre => h j (by omega) pre)]
    congr 1
    funext pre
    rw [h (k + 1) le_rfl pre]
end Indices
end ThreeSum.StoredReporting
set_option autoImplicit false
open ThreeSum ThreeSum.StoredReporting
set_option maxRecDepth 8000
open Finset
open scoped BigOperators
open GlobalEncoding LocalGraph LocalCoverBounds RawIncidences RawReporting RawPrefixCounts
open BlockRows BlockEncoding BlockForced
variable {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
  [DecidableEq α] [DecidableEq β] [DecidableEq γ]
namespace ThreeSum.StoredReporting
theorem _root_.solution {h J k : ℕ} (P d : ℤ)
    (A : Finset α) (B : Finset β) (C : Finset γ)
    (a : α → ℤ) (b : β → ℤ) (c : γ → ℤ) (w : Wanted h J α) (hk : k ≤ J) :
    storedFrontier P d A B C a b c w k =
      RawReporting.frontier (rawOn h J P d (A ×ˢ (B ×ˢ C)) a b c) w k := by
  apply frontier_congr_query
  intro j hj pre
  exact storedQuery_eq_prefixQuery P d A B C a b c w pre (hj.trans hk)
end ThreeSum.StoredReporting
