-- Prove2me | solution 1 for DeletionCode.ObstructionProbability.obstructionEvent_subset_union
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-19T07:18:53.94868+00:00
-- url     : https://prove2.me/submissions/b7cc559e-bcde-4830-ab41-b458134fac66

import Definitions.hex_e1.hex_48.Def_DeletionCode_VerifiedConflictGraphWitness
import Definitions.hex_d0.hex_87.Def_DeletionCode_WitnessCounting
import Definitions.hex_c2.hex_d2.Def_DeletionCode_RandomHash
import Definitions.hex_75.hex_ec.Def_DeletionCode_ObstructionProbability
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
import Theorems.hex_8d.hex_0f.Thm_DeletionCode_IntegerTorusMap_jointHash_apply
import Theorems.hex_d8.hex_44.Thm_DeletionCode_RandomHash_independent
import Theorems.hex_1b.hex_93.Thm_DeletionCode_SupportInclusion_supportComponentMap_mk
import Theorems.hex_23.hex_dc.Thm_DeletionCode_VerifiedConflictGraphWitness_bounded_witness
import Theorems.hex_72.hex_6d.Thm_DeletionCode_WalkSelection_ScanState_generating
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
attribute [local simp] DeletionCode.IntegerTorusMap.jointHash_apply
attribute [local simp] DeletionCode.SupportInclusion.supportComponentMap_mk



set_option autoImplicit true
open DeletionCode DeletionCode.ObstructionProbability
open MeasureTheory Windows HeaderRecovery SignedSupport SignedRuleCount RuleSetGraph
open CircleHash CircleUniform ConflictGraphWitness WitnessCounting
open scoped BigOperators ENNReal
variable {n : ℕ}
namespace DeletionCode.ObstructionProbability
theorem _root_.solution (t k Q : ℕ) (ht : 2 ≤ t) (hQ : 2 ≤ Q)
    (x : Bits n) :
    obstructionEvent t k Q x ⊆
      ⋃ R ∈ Finset.Icc 2 (cutoff t k), candidateEvent t k Q R x := by
  intro weights hbad
  obtain ⟨v, hv, hnot⟩ := hbad
  obtain ⟨U, hU, hgen⟩ :=
    VerifiedConflictGraphWitness.bounded_witness ht hQ (realWeightedHash weights) v hnot
  apply Set.mem_iUnion.mpr
  refine ⟨U.card, Set.mem_iUnion.mpr ⟨?_, ?_⟩⟩
  · exact Finset.mem_Icc.mpr ⟨hU.bounds.size_lower, hU.bounds.size_upper⟩
  · refine ⟨U, ⟨?_, hU.bounds, hU.generating.independent⟩, ?_⟩
    · simpa only [hv] using hgen
    · intro u hu
      exact (hU.surviving u hu).2
end DeletionCode.ObstructionProbability
