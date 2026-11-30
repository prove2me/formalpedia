-- Prove2me | solution 1 for QEC.Locality.WeightedBoundaryEdgeRecursion.initialBoundary_incident_subset_ownerBoundary
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-05T17:45:27.215085+00:00
-- url     : https://prove2.me/submissions/a8e4d767-19d4-43c8-aff3-2fad7b6b3abc

import Definitions.hex_c9.hex_d0.Def_QEC_Locality_SeparatorProfile_StoppedRecursion
import Definitions.hex_8f.hex_d3.Def_QEC_Locality_SeparatorProfile_Weighted
import Definitions.hex_9e.hex_b8.Def_QEC_Locality_SeparatorProfile_WeightedRefinement
import Theorems.hex_d8.hex_9c.Thm_QEC_Locality_WeightedBoundaryEdgeRecursion_edgeRegion_subset
import Theorems.hex_5a.hex_ba.Thm_QEC_Coding_ChainComplexData_pureZLogicalQuotientEquivMiddleHomology_mk
import Theorems.hex_1b.hex_82.Thm_QEC_Coding_FiniteSymplectic_form_apply
import Theorems.hex_1c.hex_8f.Thm_QEC_Coding_PauliSymplectic_binaryPauliKrausFamily_operator
import Theorems.hex_17.hex_ec.Thm_QEC_Locality_BGKLSeparatorTree_IsNode_trans
import Theorems.hex_5d.hex_29.Thm_QEC_Locality_EdgeRestrictedStoppedRecursion_edgeRegion_subset
import Theorems.hex_c4.hex_f5.Thm_QEC_Locality_MarkedSeparatorSpine_exposedSide_stop
import Theorems.hex_5b.hex_39.Thm_QEC_Locality_edgeIncidentVertices_mono
import Theorems.hex_81.hex_5a.Thm_QEC_QLDPC_CheckIncidence_mem_checkSupport
import Theorems.hex_70.hex_b2.Thm_QEC_QLDPC_CheckIncidence_mem_variableSupport
import Theorems.hex_6f.hex_d0.Thm_QEC_QLDPC_chainComplexBoundaryIncidence_checkSupport_inl
import Theorems.hex_56.hex_1b.Thm_QEC_QLDPC_chainComplexBoundaryIncidence_checkSupport_inr
import Theorems.hex_60.hex_55.Thm_QEC_QLDPC_chainComplexBoundaryIncidence_incident_inl
import Theorems.hex_d6.hex_a3.Thm_QEC_QLDPC_chainComplexBoundaryIncidence_incident_inr
import Theorems.hex_de.hex_26.Thm_QEC_QLDPC_chainComplexCSSRowCheck_support_eq_checkSupport
import Theorems.hex_5f.hex_32.Thm_QEC_QLDPC_chainComplexCSSRowCheck_support_inl
import Theorems.hex_e8.hex_fb.Thm_QEC_QLDPC_chainComplexCSSRowCheck_support_inr
import Theorems.hex_65.hex_ff.Thm_QEC_QLDPC_chainComplexCSSRowCheck_weight_inl
import Theorems.hex_60.hex_4a.Thm_QEC_QLDPC_chainComplexCSSRowCheck_weight_inr
import Theorems.hex_3e.hex_35.Thm_QEC_QLDPC_mem_chainComplexCSSRowChecks
import Theorems.hex_15.hex_1b.Thm_QEC_Semantics_DensityOperator_pureOfNonzero_apply
import Theorems.hex_66.hex_69.Thm_QEC_Semantics_DensityOperator_pureOfNonzero_toOperator
import Theorems.hex_e1.hex_98.Thm_QEC_Semantics_FiniteSubsystem_card_complementCoordinates
import Theorems.hex_9a.hex_13.Thm_QEC_Semantics_FiniteSubsystem_card_selectedCoordinates
import Theorems.hex_0f.hex_78.Thm_QEC_Semantics_FiniteSubsystem_extendLocal_apply_localEmbedding
import Theorems.hex_09.hex_f3.Thm_QEC_Semantics_FiniteSubsystem_localEmbedding_apply
import Theorems.hex_66.hex_50.Thm_QEC_Semantics_FiniteSubsystem_selectedPartialTrace_toLinearMap
import Theorems.hex_7c.hex_8d.Thm_QEC_Semantics_OperatorMatrix_matrixUnit_apply
import Theorems.hex_9b.hex_1a.Thm_QEC_Semantics_QuantumChannel_comp_apply
import Theorems.hex_e5.hex_80.Thm_QEC_Semantics_QuantumChannel_id_apply
import Theorems.hex_55.hex_bb.Thm_QEC_Semantics_Qubit_localXSupport_apply
import Theorems.hex_b3.hex_00.Thm_QEC_Semantics_Qubit_localZSupport_apply
import Theorems.hex_a9.hex_33.Thm_QEC_Semantics_QuditSubsystem_additionalRetainedFactorSwap_apply_tmul
import Theorems.hex_58.hex_f5.Thm_QEC_Semantics_QuditSubsystem_replacementFactorizedKraus_operator
import Theorems.hex_4d.hex_5b.Thm_QEC_Semantics_UnitaryTransport_conjDensity_apply
import Theorems.hex_8a.hex_12.Thm_QEC_Semantics_UnitaryTransport_conjDensity_toOperator
import Theorems.hex_ff.hex_7b.Thm_QEC_Semantics_partialTraceRightRaw_cptp_toLinearMap
import Theorems.hex_b7.hex_da.Thm_QEC_Semantics_partialTraceRightRaw_mapDensity_toOperator
attribute [local simp] QEC.Coding.ChainComplexData.pureZLogicalQuotientEquivMiddleHomology_mk
attribute [local simp] QEC.Coding.FiniteSymplectic.form_apply
attribute [local simp] QEC.Coding.PauliSymplectic.binaryPauliKrausFamily_operator
attribute [local simp] QEC.Locality.MarkedSeparatorSpine.exposedSide_stop
attribute [local simp] QEC.QLDPC.CheckIncidence.mem_checkSupport
attribute [local simp] QEC.QLDPC.CheckIncidence.mem_variableSupport
attribute [local simp] QEC.QLDPC.chainComplexBoundaryIncidence_checkSupport_inl
attribute [local simp] QEC.QLDPC.chainComplexBoundaryIncidence_checkSupport_inr
attribute [local simp] QEC.QLDPC.chainComplexBoundaryIncidence_incident_inl
attribute [local simp] QEC.QLDPC.chainComplexBoundaryIncidence_incident_inr
attribute [local simp] QEC.QLDPC.chainComplexCSSRowCheck_support_eq_checkSupport
attribute [local simp] QEC.QLDPC.chainComplexCSSRowCheck_support_inl
attribute [local simp] QEC.QLDPC.chainComplexCSSRowCheck_support_inr
attribute [local simp] QEC.QLDPC.chainComplexCSSRowCheck_weight_inl
attribute [local simp] QEC.QLDPC.chainComplexCSSRowCheck_weight_inr
attribute [local simp] QEC.QLDPC.mem_chainComplexCSSRowChecks
attribute [local simp] QEC.Semantics.DensityOperator.pureOfNonzero_apply
attribute [local simp] QEC.Semantics.DensityOperator.pureOfNonzero_toOperator
attribute [local simp] QEC.Semantics.FiniteSubsystem.card_complementCoordinates
attribute [local simp] QEC.Semantics.FiniteSubsystem.card_selectedCoordinates
attribute [local simp] QEC.Semantics.FiniteSubsystem.extendLocal_apply_localEmbedding
attribute [local simp] QEC.Semantics.FiniteSubsystem.localEmbedding_apply
attribute [local simp] QEC.Semantics.FiniteSubsystem.selectedPartialTrace_toLinearMap
attribute [local simp] QEC.Semantics.OperatorMatrix.matrixUnit_apply
attribute [local simp] QEC.Semantics.QuantumChannel.comp_apply
attribute [local simp] QEC.Semantics.QuantumChannel.id_apply
attribute [local simp] QEC.Semantics.Qubit.localXSupport_apply
attribute [local simp] QEC.Semantics.Qubit.localZSupport_apply
attribute [local simp] QEC.Semantics.QuditSubsystem.additionalRetainedFactorSwap_apply_tmul
attribute [local simp] QEC.Semantics.QuditSubsystem.replacementFactorizedKraus_operator
attribute [local simp] QEC.Semantics.UnitaryTransport.conjDensity_apply
attribute [local simp] QEC.Semantics.UnitaryTransport.conjDensity_toOperator
attribute [local simp] QEC.Semantics.partialTraceRightRaw_cptp_toLinearMap
attribute [local simp] QEC.Semantics.partialTraceRightRaw_mapDensity_toOperator


section
namespace QEC.Locality
universe u
variable {ι : Type u} [Fintype ι] [DecidableEq ι]
private theorem weighted_first_terminal_incident_subset
    {G : ConnectivityGraph ι} {r spineBudget : Nat}
    {edges : Finset (ι × ι)} {vertices boundary : Finset ι}
    (hsubset : edges ⊆ directedEdgeFinset G)
    (hincident : edgeIncidentVertices edges ⊆ vertices)
    (spine : MarkedSeparatorSpine (edgeRestrictedGraph G edges) boundary vertices)
    (tree : WeightedBoundaryEdgeRecursion G r spineBudget
      (weightedSpineFirstEdges edges spine.exposedSide)
      (weightedSpineChildCarrier spine.exposedSide (markedSpineSeparatorUnion spine))
      (weightedSpineChildBoundary boundary spine.exposedSide
        (markedSpineSeparatorUnion spine)))
    (owner : tree.edgeOwnerType) :
    edgeIncidentVertices (tree.edgeRegion owner) ⊆
      weightedSpineChildCarrier spine.exposedSide (markedSpineSeparatorUnion spine) := by
  apply (edgeIncidentVertices_mono (tree.edgeRegion_subset owner)).trans
  exact weightedSpineFirstEdges_incident_subset G hsubset hincident spine
private theorem weighted_second_terminal_incident_subset
    {G : ConnectivityGraph ι} {r spineBudget : Nat}
    {edges : Finset (ι × ι)} {vertices boundary : Finset ι}
    (hsubset : edges ⊆ directedEdgeFinset G)
    (hincident : edgeIncidentVertices edges ⊆ vertices)
    (spine : MarkedSeparatorSpine (edgeRestrictedGraph G edges) boundary vertices)
    (tree : WeightedBoundaryEdgeRecursion G r spineBudget
      (weightedSpineSecondEdges edges spine.exposedSide spine.stopSides.1)
      (weightedSpineChildCarrier spine.stopSides.1 (markedSpineSeparatorUnion spine))
      (weightedSpineChildBoundary boundary spine.stopSides.1
        (markedSpineSeparatorUnion spine)))
    (owner : tree.edgeOwnerType) :
    edgeIncidentVertices (tree.edgeRegion owner) ⊆
      weightedSpineChildCarrier spine.stopSides.1 (markedSpineSeparatorUnion spine) := by
  apply (edgeIncidentVertices_mono (tree.edgeRegion_subset owner)).trans
  exact weightedSpineSecondEdges_incident_subset G hsubset hincident spine
private theorem weighted_third_terminal_incident_subset
    {G : ConnectivityGraph ι} {r spineBudget : Nat}
    {edges : Finset (ι × ι)} {vertices boundary : Finset ι}
    (hincident : edgeIncidentVertices edges ⊆ vertices)
    (spine : MarkedSeparatorSpine (edgeRestrictedGraph G edges) boundary vertices)
    (tree : WeightedBoundaryEdgeRecursion G r spineBudget
      (weightedSpineThirdEdges edges spine.exposedSide spine.stopSides.1)
      (weightedSpineChildCarrier spine.stopSides.2 (markedSpineSeparatorUnion spine))
      (weightedSpineChildBoundary boundary spine.stopSides.2
        (markedSpineSeparatorUnion spine)))
    (owner : tree.edgeOwnerType) :
    edgeIncidentVertices (tree.edgeRegion owner) ⊆
      weightedSpineChildCarrier spine.stopSides.2 (markedSpineSeparatorUnion spine) := by
  apply (edgeIncidentVertices_mono (tree.edgeRegion_subset owner)).trans
  exact weightedSpineThirdEdges_incident_subset G hincident spine
end QEC.Locality
end

set_option autoImplicit false
open QEC QEC.Locality
universe u
variable {ι : Type u} [Fintype ι] [DecidableEq ι]
namespace QEC.Locality
namespace WeightedBoundaryEdgeRecursion
theorem _root_.solution
    {G : ConnectivityGraph ι} {r spineBudget : Nat}
    {edges : Finset (ι × ι)} {vertices boundary : Finset ι}
    (tree : WeightedBoundaryEdgeRecursion G r spineBudget edges vertices boundary)
    (owner : tree.edgeOwnerType) :
    boundary ∩ edgeIncidentVertices (tree.edgeRegion owner) ⊆ tree.ownerBoundary owner := by
  induction tree with
  | leaf _ _ _ _ _ _ =>
      intro x hx
      simpa [ownerBoundary] using (Finset.mem_inter.mp hx).1
  | @split edges vertices boundary hsubset hsymmetric hincident hboundary hcard spine
      hseparatorCard hboundaryLarge
      firstTree secondTree thirdTree ihFirst ihSecond ihThird =>
      cases owner with
      | inl owner =>
          intro x hx
          have hxInitial := (Finset.mem_inter.mp hx).1
          have hxIncident : x ∈ edgeIncidentVertices (firstTree.edgeRegion owner) := by
            simpa [edgeRegion] using (Finset.mem_inter.mp hx).2
          have hxCarrier := weighted_first_terminal_incident_subset hsubset hincident spine
            firstTree owner hxIncident
          have hxChildBoundary : x ∈ weightedSpineChildBoundary boundary spine.exposedSide
              (markedSpineSeparatorUnion spine) :=
            Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hxInitial, hxCarrier⟩)
          simpa [ownerBoundary] using
            (ihFirst owner (Finset.mem_inter.mpr ⟨hxChildBoundary, hxIncident⟩))
      | inr owner =>
          cases owner with
          | inl owner =>
              intro x hx
              have hxInitial := (Finset.mem_inter.mp hx).1
              have hxIncident : x ∈ edgeIncidentVertices (secondTree.edgeRegion owner) := by
                simpa [edgeRegion] using (Finset.mem_inter.mp hx).2
              have hxCarrier := weighted_second_terminal_incident_subset hsubset hincident spine
                secondTree owner hxIncident
              have hxChildBoundary : x ∈ weightedSpineChildBoundary boundary spine.stopSides.1
                  (markedSpineSeparatorUnion spine) :=
                Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hxInitial, hxCarrier⟩)
              simpa [ownerBoundary] using
                (ihSecond owner (Finset.mem_inter.mpr ⟨hxChildBoundary, hxIncident⟩))
          | inr owner =>
              intro x hx
              have hxInitial := (Finset.mem_inter.mp hx).1
              have hxIncident : x ∈ edgeIncidentVertices (thirdTree.edgeRegion owner) := by
                simpa [edgeRegion] using (Finset.mem_inter.mp hx).2
              have hxCarrier := weighted_third_terminal_incident_subset hincident spine
                thirdTree owner hxIncident
              have hxChildBoundary : x ∈ weightedSpineChildBoundary boundary spine.stopSides.2
                  (markedSpineSeparatorUnion spine) :=
                Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hxInitial, hxCarrier⟩)
              simpa [ownerBoundary] using
                (ihThird owner (Finset.mem_inter.mpr ⟨hxChildBoundary, hxIncident⟩))
end WeightedBoundaryEdgeRecursion
end QEC.Locality
