-- Prove2me | solution 1 for DeletionCode.UniqueWordCount.most_words_unique_real
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-19T06:59:46.057193+00:00
-- url     : https://prove2.me/submissions/a208f710-8483-4492-aa08-201bfddcac9d

import Definitions.hex_99.hex_14.Def_DeletionCode_FiniteConflictGraph
import Definitions.hex_32.hex_21.Def_DeletionCode_OverlapCollision
import Definitions.hex_57.hex_37.Def_DeletionCode_FinitePairUnion
import Definitions.hex_20.hex_b6.Def_DeletionCode_UniqueWordParameters
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Definitions.hex_45.hex_67.Def_DeletionCode_UniqueWordCount
import Theorems.hex_64.hex_87.Thm_DeletionCode_UniqueWordCount_card_unique_lower_bound_real
import Theorems.hex_62.hex_ed.Thm_DeletionCode_AlignmentTrace_Trace_matchedAnchor_end
import Theorems.hex_4a.hex_48.Thm_DeletionCode_AlignmentTrace_Trace_matchedAnchor_zero
import Theorems.hex_1c.hex_8f.Thm_DeletionCode_BlockPartition_mem_attachedBlocks
import Theorems.hex_43.hex_66.Thm_DeletionCode_BlockPartition_mem_blockOf
import Theorems.hex_09.hex_a3.Thm_DeletionCode_BlockPartition_mem_blocks
import Theorems.hex_8e.hex_f0.Thm_DeletionCode_CatalogueAlgebra_rational_neg
import Theorems.hex_83.hex_83.Thm_DeletionCode_CatalogueAlgebra_rational_zero
import Theorems.hex_e6.hex_bc.Thm_DeletionCode_ComponentFibers_mem_fiber
import Theorems.hex_a6.hex_5b.Thm_DeletionCode_FiniteRelationBlocks_mem_selectedBlocks
import Theorems.hex_d5.hex_c4.Thm_DeletionCode_FiniteWalkRules_rational_step
import Theorems.hex_7a.hex_6e.Thm_DeletionCode_FiniteWalkRules_selectedRules_empty
import Theorems.hex_3c.hex_5f.Thm_DeletionCode_FiniteWalkRules_selectedRules_insert
import Theorems.hex_1b.hex_93.Thm_DeletionCode_SupportInclusion_supportComponentMap_mk
import Theorems.hex_be.hex_7a.Thm_DeletionCode_UniqueWordParameters_half_words_le_seven_eighths_real
import Theorems.hex_30.hex_bf.Thm_DeletionCode_UniqueWordParameters_seven_eighths_le_retained_real
import Theorems.hex_af.hex_b9.Thm_DeletionCode_UniqueWordParameters_uniquenessLength_eq_natCeil
import Theorems.hex_cb.hex_f8.Thm_DeletionCode_UniqueWordParameters_uniquenessLength_ge_two
attribute [local simp] DeletionCode.AlignmentTrace.Trace.matchedAnchor_end
attribute [local simp] DeletionCode.AlignmentTrace.Trace.matchedAnchor_zero
attribute [local simp] DeletionCode.BlockPartition.mem_attachedBlocks
attribute [local simp] DeletionCode.BlockPartition.mem_blockOf
attribute [local simp] DeletionCode.BlockPartition.mem_blocks
attribute [local simp] DeletionCode.CatalogueAlgebra.rational_neg
attribute [local simp] DeletionCode.CatalogueAlgebra.rational_zero
attribute [local simp] DeletionCode.ComponentFibers.mem_fiber
attribute [local simp] DeletionCode.FiniteRelationBlocks.mem_selectedBlocks
attribute [local simp] DeletionCode.FiniteWalkRules.rational_step
attribute [local simp] DeletionCode.FiniteWalkRules.selectedRules_empty
attribute [local simp] DeletionCode.FiniteWalkRules.selectedRules_insert
attribute [local simp] DeletionCode.SupportInclusion.supportComponentMap_mk



set_option autoImplicit true
open DeletionCode DeletionCode.UniqueWordCount
open Windows HeaderRecovery
attribute [local instance] Classical.propDecidable
namespace DeletionCode.UniqueWordCount
theorem _root_.solution (n : ℕ) (hn : 1 ≤ n) :
    let k := 2 * ⌈Real.logb 2 (n : ℝ)⌉₊ + 2
    (1 - (n.choose 2 : ℝ) / (2 : ℝ) ^ k) * (2 : ℝ) ^ n ≤ (uniqueWords n k).card ∧
    (7 / 8 : ℝ) * (2 : ℝ) ^ n ≤ (1 - (n.choose 2 : ℝ) / (2 : ℝ) ^ k) * (2 : ℝ) ^ n ∧
    (2 : ℝ) ^ (n - 1) ≤ (7 / 8 : ℝ) * (2 : ℝ) ^ n := by
  dsimp
  rw [← UniqueWordParameters.uniquenessLength_eq_natCeil n]
  exact ⟨card_unique_lower_bound_real n _ (by
      have h := UniqueWordParameters.uniquenessLength_ge_two n
      omega),
    UniqueWordParameters.seven_eighths_le_retained_real n,
    UniqueWordParameters.half_words_le_seven_eighths_real n hn⟩
end DeletionCode.UniqueWordCount
