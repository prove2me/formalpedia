-- Prove2me | solution 1 for QEC.Coding.FiberBundle.HHO20DistanceBalancing.balanced_distanceBounds
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-07T12:29:43.647284+00:00
-- url     : https://prove2.me/submissions/e7af3e6a-978c-4398-afab-4f9845172b85

import Definitions.hex_57.hex_6a.Def_QEC_Coding_CodeReduction_DistanceBalancing_Dimension
import Definitions.hex_96.hex_4f.Def_QEC_Coding_FiberBundle_ClassicalLDPCBalance
import Definitions.hex_c3.hex_ad.Def_QEC_Coding_FiberBundle_ExplicitFamily_CohomologyDimension
import Definitions.hex_97.hex_13.Def_QEC_Coding_FiberBundle_ExplicitFamily_DistanceBalancing
import Theorems.hex_2e.hex_4f.Thm_QEC_Coding_FiberBundle_HHO20DistanceBalancing_balancedData_sourceChainComplex
import Theorems.hex_5a.hex_ba.Thm_QEC_Coding_ChainComplexData_pureZLogicalQuotientEquivMiddleHomology_mk
import Theorems.hex_b8.hex_6c.Thm_QEC_Coding_ClassicalWeightReduction_boundary_single
import Theorems.hex_17.hex_8d.Thm_QEC_Coding_ClassicalWeightReduction_linearMapOfBasisImages_single
import Theorems.hex_19.hex_ca.Thm_QEC_Coding_ClassicalWeightReduction_originalBoundary_single
import Theorems.hex_ed.hex_69.Thm_QEC_Coding_DistanceBalancing_distanceBounds_of_classical_surjective
import Theorems.hex_3f.hex_0b.Thm_QEC_Coding_DistanceBalancing_homologySliceMap_mk
import Theorems.hex_ca.hex_5e.Thm_QEC_Coding_DistanceBalancing_kernelTensorToSlices_tmul
import Theorems.hex_c2.hex_0b.Thm_QEC_Coding_FiberBundle_RandomBase_baseSupportRelation_randomFiberBundleData_iff
import Theorems.hex_0e.hex_71.Thm_QEC_Coding_FiberBundle_RandomBase_card_bitNeighbor_incidenceRelation
import Theorems.hex_05.hex_c2.Thm_QEC_Coding_FiberBundle_RandomBase_card_checkNeighbor_incidenceRelation
import Theorems.hex_de.hex_5d.Thm_QEC_Coding_FiberBundle_RandomBase_cohomologyDistanceAtLeast_weightReduced_randomFiberBundleData
import Theorems.hex_d1.hex_b8.Thm_QEC_Coding_FiberBundle_RandomBase_columnDistribution_apply
import Theorems.hex_fe.hex_13.Thm_QEC_Coding_FiberBundle_RandomBase_distribution_apply
import Theorems.hex_47.hex_32.Thm_QEC_Coding_FiberBundle_RandomBase_groupedDistribution_apply
import Theorems.hex_10.hex_92.Thm_QEC_Coding_FiberBundle_RandomBase_homologyDistanceAtLeast_weightReduced_randomFiberBundleData
import Theorems.hex_1f.hex_2c.Thm_QEC_Coding_FiberBundle_RandomBase_independentProduct_apply
import Theorems.hex_90.hex_77.Thm_QEC_Coding_FiberBundle_RandomBase_weightReducedBoundary_surjective
import Theorems.hex_c9.hex_a3.Thm_QEC_Coding_FiberBundle_RandomBase_weightReducedClassicalDistanceAtLeast
import Theorems.hex_88.hex_09.Thm_QEC_Coding_FiberBundle_RandomPartition_baseSample_apply
import Theorems.hex_6c.hex_e7.Thm_QEC_Coding_FiberBundle_RandomPartition_isTail_twistSample
import Theorems.hex_ba.hex_02.Thm_QEC_Coding_FiberBundle_RandomPartition_typeTwist_twistSample
import Theorems.hex_9f.hex_97.Thm_QEC_Coding_FiberBundle_RandomTwist_distribution_apply
import Theorems.hex_a1.hex_94.Thm_QEC_Coding_FiberBundle_TwistGraph_blockEquiv_apply
import Theorems.hex_57.hex_66.Thm_QEC_Coding_FiberBundle_TwistGraph_conj_stdAddChar_neg
import Theorems.hex_50.hex_08.Thm_QEC_Coding_FiberBundle_TwistGraph_inNeighbor_eq_sub
import Theorems.hex_f9.hex_2d.Thm_QEC_Coding_FiberBundle_TwistGraph_inNeighbor_outNeighbor
import Theorems.hex_27.hex_a5.Thm_QEC_Coding_FiberBundle_TwistGraph_mem_badHeavyLayerSet_iff
import Theorems.hex_69.hex_18.Thm_QEC_Coding_FiberBundle_TwistGraph_mem_badNonheavyLayerSet_iff
import Theorems.hex_34.hex_a3.Thm_QEC_Coding_FiberBundle_TwistGraph_mem_heavyLayerSet_iff
import Theorems.hex_0e.hex_26.Thm_QEC_Coding_FiberBundle_TwistGraph_mem_lightLayerSet_iff
import Theorems.hex_41.hex_95.Thm_QEC_Coding_FiberBundle_TwistGraph_mem_mediumLayerSet_iff
import Theorems.hex_cc.hex_9d.Thm_QEC_Coding_FiberBundle_TwistGraph_mem_nonheavyLayerSet_iff
import Theorems.hex_be.hex_d8.Thm_QEC_Coding_FiberBundle_TwistGraph_mem_twoSidedLightTypeSet_iff
import Theorems.hex_a9.hex_30.Thm_QEC_Coding_FiberBundle_TwistGraph_mem_usableHeavyLayerSet_iff
import Theorems.hex_9b.hex_f8.Thm_QEC_Coding_FiberBundle_TwistGraph_mem_usableNonheavyLayerSet_iff
import Theorems.hex_df.hex_7c.Thm_QEC_Coding_FiberBundle_TwistGraph_outNeighbor_eq_add
import Theorems.hex_2b.hex_38.Thm_QEC_Coding_FiberBundle_TwistGraph_outNeighbor_inNeighbor
import Theorems.hex_e6.hex_47.Thm_QEC_Coding_FiberBundle_cohomologyDistanceAtLeast_explicit
import Theorems.hex_85.hex_d6.Thm_QEC_Coding_FiberBundle_homologyBaseProjection_add
import Theorems.hex_79.hex_7a.Thm_QEC_Coding_FiberBundle_homologyDistanceAtLeast_explicit
import Theorems.hex_74.hex_4c.Thm_QEC_Coding_FiberBundle_mem_horizontalBoundaryShadow_iff
import Theorems.hex_4a.hex_34.Thm_QEC_Coding_FiberBundle_multipleRotation_val
import Theorems.hex_20.hex_45.Thm_QEC_Coding_FiberBundle_translateBundleWord_apply_inl
import Theorems.hex_f6.hex_82.Thm_QEC_Coding_FiberBundle_translateBundleWord_apply_inr
import Theorems.hex_1b.hex_82.Thm_QEC_Coding_FiniteSymplectic_form_apply
import Theorems.hex_8e.hex_16.Thm_QEC_Coding_dualChainComplex_boundary1
import Theorems.hex_f5.hex_f0.Thm_QEC_Coding_dualChainComplex_boundary2
import Theorems.hex_ca.hex_5b.Thm_QEC_Coding_middleCohomologyDistanceAtLeast_dual_iff
import Theorems.hex_cb.hex_9d.Thm_QEC_Coding_middleHomologyDistanceAtLeast_dual_iff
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
import Theorems.hex_7c.hex_8d.Thm_QEC_Semantics_OperatorMatrix_matrixUnit_apply
import Theorems.hex_9b.hex_1a.Thm_QEC_Semantics_QuantumChannel_comp_apply
import Theorems.hex_e5.hex_80.Thm_QEC_Semantics_QuantumChannel_id_apply
import Theorems.hex_55.hex_bb.Thm_QEC_Semantics_Qubit_localXSupport_apply
import Theorems.hex_b3.hex_00.Thm_QEC_Semantics_Qubit_localZSupport_apply
import Theorems.hex_4d.hex_5b.Thm_QEC_Semantics_UnitaryTransport_conjDensity_apply
import Theorems.hex_8a.hex_12.Thm_QEC_Semantics_UnitaryTransport_conjDensity_toOperator
import Theorems.hex_ff.hex_7b.Thm_QEC_Semantics_partialTraceRightRaw_cptp_toLinearMap
import Theorems.hex_b7.hex_da.Thm_QEC_Semantics_partialTraceRightRaw_mapDensity_toOperator
attribute [local simp] QEC.Coding.ChainComplexData.pureZLogicalQuotientEquivMiddleHomology_mk
attribute [local simp] QEC.Coding.ClassicalWeightReduction.boundary_single
attribute [local simp] QEC.Coding.ClassicalWeightReduction.linearMapOfBasisImages_single
attribute [local simp] QEC.Coding.ClassicalWeightReduction.originalBoundary_single
attribute [local simp] QEC.Coding.DistanceBalancing.homologySliceMap_mk
attribute [local simp] QEC.Coding.DistanceBalancing.kernelTensorToSlices_tmul
attribute [local simp] QEC.Coding.FiberBundle.RandomBase.baseSupportRelation_randomFiberBundleData_iff
attribute [local simp] QEC.Coding.FiberBundle.RandomBase.card_bitNeighbor_incidenceRelation
attribute [local simp] QEC.Coding.FiberBundle.RandomBase.card_checkNeighbor_incidenceRelation
attribute [local simp] QEC.Coding.FiberBundle.RandomBase.columnDistribution_apply
attribute [local simp] QEC.Coding.FiberBundle.RandomBase.distribution_apply
attribute [local simp] QEC.Coding.FiberBundle.RandomBase.groupedDistribution_apply
attribute [local simp] QEC.Coding.FiberBundle.RandomBase.independentProduct_apply
attribute [local simp] QEC.Coding.FiberBundle.RandomPartition.baseSample_apply
attribute [local simp] QEC.Coding.FiberBundle.RandomPartition.isTail_twistSample
attribute [local simp] QEC.Coding.FiberBundle.RandomPartition.typeTwist_twistSample
attribute [local simp] QEC.Coding.FiberBundle.RandomTwist.distribution_apply
attribute [local simp] QEC.Coding.FiberBundle.TwistGraph.blockEquiv_apply
attribute [local simp] QEC.Coding.FiberBundle.TwistGraph.conj_stdAddChar_neg
attribute [local simp] QEC.Coding.FiberBundle.TwistGraph.inNeighbor_eq_sub
attribute [local simp] QEC.Coding.FiberBundle.TwistGraph.inNeighbor_outNeighbor
attribute [local simp] QEC.Coding.FiberBundle.TwistGraph.mem_badHeavyLayerSet_iff
attribute [local simp] QEC.Coding.FiberBundle.TwistGraph.mem_badNonheavyLayerSet_iff
attribute [local simp] QEC.Coding.FiberBundle.TwistGraph.mem_heavyLayerSet_iff
attribute [local simp] QEC.Coding.FiberBundle.TwistGraph.mem_lightLayerSet_iff
attribute [local simp] QEC.Coding.FiberBundle.TwistGraph.mem_mediumLayerSet_iff
attribute [local simp] QEC.Coding.FiberBundle.TwistGraph.mem_nonheavyLayerSet_iff
attribute [local simp] QEC.Coding.FiberBundle.TwistGraph.mem_twoSidedLightTypeSet_iff
attribute [local simp] QEC.Coding.FiberBundle.TwistGraph.mem_usableHeavyLayerSet_iff
attribute [local simp] QEC.Coding.FiberBundle.TwistGraph.mem_usableNonheavyLayerSet_iff
attribute [local simp] QEC.Coding.FiberBundle.TwistGraph.outNeighbor_eq_add
attribute [local simp] QEC.Coding.FiberBundle.TwistGraph.outNeighbor_inNeighbor
attribute [local simp] QEC.Coding.FiberBundle.homologyBaseProjection_add
attribute [local simp] QEC.Coding.FiberBundle.mem_horizontalBoundaryShadow_iff
attribute [local simp] QEC.Coding.FiberBundle.multipleRotation_val
attribute [local simp] QEC.Coding.FiberBundle.translateBundleWord_apply_inl
attribute [local simp] QEC.Coding.FiberBundle.translateBundleWord_apply_inr
attribute [local simp] QEC.Coding.FiniteSymplectic.form_apply
attribute [local simp] QEC.Coding.dualChainComplex_boundary1
attribute [local simp] QEC.Coding.dualChainComplex_boundary2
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
attribute [local simp] QEC.Semantics.OperatorMatrix.matrixUnit_apply
attribute [local simp] QEC.Semantics.QuantumChannel.comp_apply
attribute [local simp] QEC.Semantics.QuantumChannel.id_apply
attribute [local simp] QEC.Semantics.Qubit.localXSupport_apply
attribute [local simp] QEC.Semantics.Qubit.localZSupport_apply
attribute [local simp] QEC.Semantics.UnitaryTransport.conjDensity_apply
attribute [local simp] QEC.Semantics.UnitaryTransport.conjDensity_toOperator
attribute [local simp] QEC.Semantics.partialTraceRightRaw_cptp_toLinearMap
attribute [local simp] QEC.Semantics.partialTraceRightRaw_mapDensity_toOperator


attribute [local simp] QEC.Coding.FiberBundle.HHO20DistanceBalancing.balancedData_sourceChainComplex

set_option autoImplicit false
open QEC QEC.Coding QEC.Coding.FiberBundle QEC.Coding.FiberBundle.HHO20DistanceBalancing
open QEC.Coding
namespace QEC.Coding.FiberBundle.HHO20DistanceBalancing
theorem _root_.solution
    {rMain typeCount ell DeltaMain rBalance DeltaBalance : Nat}
    [NeZero typeCount] [NeZero ell] [NeZero (ell - 1)]
    (baseSample : RandomBase.Sample rMain)
    (twistSample : RandomTwist.Sample rMain typeCount ell)
    (balanceSample : RandomBase.Sample rBalance)
    (hDeltaMain : 1 ≤ DeltaMain)
    (hMainGood : RandomBase.IsFullyGood
      (Delta := DeltaMain) baseSample)
    (hLTC : TwistGraph.HasHHO20LocalTestability
      DeltaMain baseSample twistSample)
    (hDeltaBalance : 1 ≤ DeltaBalance)
    (hBalanceGood : RandomBase.IsFullyGood
      (Delta := DeltaBalance) balanceSample) :
    MiddleHomologyDistanceAtLeast
        (DistanceBalancing.chainComplex
          (balancedData baseSample twistSample balanceSample))
        (((4 * rBalance) / 5) *
          mainReducedCohomologyDistance rMain ell DeltaMain) ∧
      MiddleCohomologyDistanceAtLeast
        (DistanceBalancing.chainComplex
          (balancedData baseSample twistSample balanceSample))
        (mainReducedHomologyDistance rMain ell DeltaMain) := by
  let mainData := RandomTwist.fiberBundleData baseSample twistSample
  let reducedData := weightReducedData mainData
  let K := mainComplex baseSample twistSample
  have hInitialHomology :
      HomologyDistanceAtLeast mainData
        ((ell * (4 * rMain)) / (5000 * DeltaMain)) :=
    homologyDistanceAtLeast_explicit
      baseSample twistSample hMainGood.1.2.1 hMainGood.1.2.2 hLTC
        hDeltaMain
  have hInitialCohomology :
      CohomologyDistanceAtLeast mainData
        (min ((ell * ell) / 2)
          ((6 * rMain) / (100000 * DeltaMain))) := by
    simpa only [ZMod.card] using
      (cohomologyDistanceAtLeast_explicit
        baseSample twistSample hMainGood.1.2.1 hDeltaMain
          hMainGood.1.1 hMainGood.2)
  have hReducedHomology :
      MiddleHomologyDistanceAtLeast K
        (mainReducedHomologyDistance rMain ell DeltaMain) := by
    exact RandomBase.homologyDistanceAtLeast_weightReduced_randomFiberBundleData
      baseSample twistSample hDeltaMain hMainGood hInitialHomology
  have hReducedCohomology :
      MiddleCohomologyDistanceAtLeast K
        (mainReducedCohomologyDistance rMain ell DeltaMain) := by
    exact RandomBase.cohomologyDistanceAtLeast_weightReduced_randomFiberBundleData
      baseSample twistSample hDeltaMain hMainGood hInitialCohomology
  have hDualHomology :
      MiddleHomologyDistanceAtLeast (dualChainComplex K)
        (mainReducedCohomologyDistance rMain ell DeltaMain) :=
    (middleHomologyDistanceAtLeast_dual_iff K _).2 hReducedCohomology
  have hDualCohomology :
      MiddleCohomologyDistanceAtLeast (dualChainComplex K)
        (mainReducedHomologyDistance rMain ell DeltaMain) :=
    (middleCohomologyDistanceAtLeast_dual_iff K _).2 hReducedHomology
  have hSurjective : Function.Surjective
      (Matrix.toLin'
        (balancedData baseSample twistSample balanceSample).classicalBoundary) := by
    simpa [balancedData] using
      (RandomBase.weightReducedBoundary_surjective
        balanceSample hDeltaBalance hBalanceGood)
  have hClassical : DistanceBalancing.ClassicalDistanceAtLeast
      (balancedData baseSample twistSample balanceSample).classicalBoundary
      ((4 * rBalance) / 5) := by
    simpa [balancedData] using
      (RandomBase.weightReducedClassicalDistanceAtLeast
        balanceSample hDeltaBalance hBalanceGood)
  apply DistanceBalancing.distanceBounds_of_classical_surjective
    (balancedData baseSample twistSample balanceSample) hSurjective
  · simpa [K] using hDualHomology
  · simpa [K] using hDualCohomology
  · exact hClassical
end QEC.Coding.FiberBundle.HHO20DistanceBalancing
