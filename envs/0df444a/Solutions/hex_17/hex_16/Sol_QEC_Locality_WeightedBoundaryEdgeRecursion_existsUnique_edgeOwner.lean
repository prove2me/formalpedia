-- Prove2me | solution 1 for QEC.Locality.WeightedBoundaryEdgeRecursion.existsUnique_edgeOwner
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-05T17:45:09.234395+00:00
-- url     : https://prove2.me/submissions/78a1b404-64eb-41dd-ba05-5d9751620365

import Definitions.hex_c9.hex_d0.Def_QEC_Locality_SeparatorProfile_StoppedRecursion
import Definitions.hex_8f.hex_d3.Def_QEC_Locality_SeparatorProfile_Weighted
import Definitions.hex_9e.hex_b8.Def_QEC_Locality_SeparatorProfile_WeightedRefinement
import Theorems.hex_d8.hex_9c.Thm_QEC_Locality_WeightedBoundaryEdgeRecursion_edgeRegion_subset
import Theorems.hex_5a.hex_ba.Thm_QEC_Coding_ChainComplexData_pureZLogicalQuotientEquivMiddleHomology_mk
import Theorems.hex_1b.hex_82.Thm_QEC_Coding_FiniteSymplectic_form_apply
import Theorems.hex_1c.hex_8f.Thm_QEC_Coding_PauliSymplectic_binaryPauliKrausFamily_operator
import Theorems.hex_5d.hex_29.Thm_QEC_Locality_EdgeRestrictedStoppedRecursion_edgeRegion_subset
import Theorems.hex_c4.hex_f5.Thm_QEC_Locality_MarkedSeparatorSpine_exposedSide_stop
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
private theorem weightedSpineEdges_exact_cover
    (edges : Finset (ι × ι)) (first second : Finset ι) :
    weightedSpineFirstEdges edges first ∪
        (weightedSpineSecondEdges edges first second ∪
          weightedSpineThirdEdges edges first second) = edges := by
  ext edge
  simp only [weightedSpineFirstEdges, weightedSpineSecondEdges, weightedSpineThirdEdges,
    Finset.mem_union, Finset.mem_filter]
  simp only [touches]
  tauto
private theorem weightedSpineEdges_pairwiseDisjoint
    (edges : Finset (ι × ι)) (first second : Finset ι) :
    Disjoint (weightedSpineFirstEdges edges first)
        (weightedSpineSecondEdges edges first second) ∧
      Disjoint (weightedSpineFirstEdges edges first)
        (weightedSpineThirdEdges edges first second) ∧
      Disjoint (weightedSpineSecondEdges edges first second)
        (weightedSpineThirdEdges edges first second) := by
  classical
  constructor
  · apply Finset.disjoint_left.mpr
    intro edge hfirst hsecond
    exact (Finset.mem_filter.mp hsecond).2.1 (Finset.mem_filter.mp hfirst).2
  constructor
  · apply Finset.disjoint_left.mpr
    intro edge hfirst hthird
    exact (Finset.mem_filter.mp hthird).2.1 (Finset.mem_filter.mp hfirst).2
  · apply Finset.disjoint_left.mpr
    intro edge hsecond hthird
    exact (Finset.mem_filter.mp hthird).2.2 (Finset.mem_filter.mp hsecond).2.2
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
    (edge : ι × ι) (hedge : edge ∈ edges) :
    ∃! owner : tree.edgeOwnerType, edge ∈ tree.edgeRegion owner := by
  classical
  induction tree generalizing edge with
  | leaf _ _ _ _ _ _ =>
      refine ⟨Unit.unit, by simpa [edgeRegion] using hedge, ?_⟩
      intro owner _
      simpa [edgeOwnerType] using (Subsingleton.elim (α := Unit) owner Unit.unit)
  | @split edges vertices boundary hsubset hsymmetric hincident hboundary hcard spine
      hseparatorCard hboundaryLarge
      firstTree secondTree thirdTree ihFirst ihSecond ihThird =>
      let firstEdges := weightedSpineFirstEdges edges spine.exposedSide
      let secondEdges := weightedSpineSecondEdges edges spine.exposedSide spine.stopSides.1
      let thirdEdges := weightedSpineThirdEdges edges spine.exposedSide spine.stopSides.1
      by_cases hfirst : edge ∈ firstEdges
      · rcases ihFirst edge hfirst with ⟨owner, howner, hunique⟩
        refine ⟨Sum.inl owner, by simpa [edgeRegion] using howner, ?_⟩
        intro candidate hcandidate
        cases candidate with
        | inl candidate =>
            exact congrArg Sum.inl (hunique candidate (by simpa [edgeRegion] using hcandidate))
        | inr candidate =>
            cases candidate with
            | inl candidate =>
                have hsecond : edge ∈ secondEdges :=
                  secondTree.edgeRegion_subset candidate (by simpa [edgeRegion] using hcandidate)
                exact False.elim
                  ((Finset.disjoint_left.mp
                    (weightedSpineEdges_pairwiseDisjoint edges spine.exposedSide
                      spine.stopSides.1).1) hfirst hsecond)
            | inr candidate =>
                have hthird : edge ∈ thirdEdges :=
                  thirdTree.edgeRegion_subset candidate (by simpa [edgeRegion] using hcandidate)
                exact False.elim
                  ((Finset.disjoint_left.mp
                    (weightedSpineEdges_pairwiseDisjoint edges spine.exposedSide
                      spine.stopSides.1).2.1) hfirst hthird)
      · by_cases hsecond : edge ∈ secondEdges
        · rcases ihSecond edge hsecond with ⟨owner, howner, hunique⟩
          refine ⟨Sum.inr (Sum.inl owner), by simpa [edgeRegion] using howner, ?_⟩
          intro candidate hcandidate
          cases candidate with
          | inl candidate =>
              have hfirst' : edge ∈ firstEdges :=
                firstTree.edgeRegion_subset candidate (by simpa [edgeRegion] using hcandidate)
              exact False.elim (hfirst hfirst')
          | inr candidate =>
              cases candidate with
              | inl candidate =>
                  exact congrArg (fun x => Sum.inr (Sum.inl x))
                    (hunique candidate (by simpa [edgeRegion] using hcandidate))
              | inr candidate =>
                  have hthird : edge ∈ thirdEdges :=
                    thirdTree.edgeRegion_subset candidate (by simpa [edgeRegion] using hcandidate)
                  exact False.elim
                    ((Finset.disjoint_left.mp
                      (weightedSpineEdges_pairwiseDisjoint edges spine.exposedSide
                        spine.stopSides.1).2.2) hsecond hthird)
        · have hthird : edge ∈ thirdEdges := by
            have hcover := Finset.ext_iff.mp
              (weightedSpineEdges_exact_cover edges spine.exposedSide spine.stopSides.1) edge
            have : edge ∈ firstEdges ∪ (secondEdges ∪ thirdEdges) := hcover.mpr hedge
            rcases Finset.mem_union.mp this with hfirst' | hrest
            · exact False.elim (hfirst hfirst')
            · rcases Finset.mem_union.mp hrest with hsecond' | hthird'
              · exact False.elim (hsecond hsecond')
              · exact hthird'
          rcases ihThird edge hthird with ⟨owner, howner, hunique⟩
          refine ⟨Sum.inr (Sum.inr owner), by simpa [edgeRegion] using howner, ?_⟩
          intro candidate hcandidate
          cases candidate with
          | inl candidate =>
              have hfirst' : edge ∈ firstEdges :=
                firstTree.edgeRegion_subset candidate (by simpa [edgeRegion] using hcandidate)
              exact False.elim (hfirst hfirst')
          | inr candidate =>
              cases candidate with
              | inl candidate =>
                  have hsecond' : edge ∈ secondEdges :=
                    secondTree.edgeRegion_subset candidate (by simpa [edgeRegion] using hcandidate)
                  exact False.elim (hsecond hsecond')
              | inr candidate =>
                  exact congrArg (fun x => Sum.inr (Sum.inr x))
                    (hunique candidate (by simpa [edgeRegion] using hcandidate))
end WeightedBoundaryEdgeRecursion
end QEC.Locality
