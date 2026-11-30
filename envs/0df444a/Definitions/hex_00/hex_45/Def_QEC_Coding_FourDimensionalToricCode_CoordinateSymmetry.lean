-- Prove2me | Definitions.hex_00.hex_45.Def_QEC_Coding_FourDimensionalToricCode_CoordinateSymmetry
-- name    : QEC_Coding_FourDimensionalToricCode_CoordinateSymmetry
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-07T04:19:23.092286+00:00
-- url     : https://prove2.me/theorems/00459d7e-7ab2-4d8c-9219-5e6220e56530
-- title:
--   Coordinate Symmetry
-- statement:
--   Definitions and structural lemmas for Coordinate Symmetry, from The Lean-QECert contributors's pinned Lean-QECert development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/FourDimensionalToricCode/CoordinateSymmetry.lean

import Definitions.hex_68.hex_83.Def_QEC_Coding_FourDimensionalToricCode_EnergyBarrierLowerBound
import Definitions.hex_ed.hex_6e.Def_QEC_Coding_FourDimensionalToricCode_MembraneSweep
import Theorems.hex_36.hex_63.Thm_QEC_Bounds_BPTCommutingProjectorModel_mem_regionSubsystem_selected_iff
import Theorems.hex_e0.hex_d2.Thm_QEC_Bounds_BPTCommutingProjectorModel_regionSubsystem_selected
import Theorems.hex_5a.hex_ba.Thm_QEC_Coding_ChainComplexData_pureZLogicalQuotientEquivMiddleHomology_mk
import Theorems.hex_1b.hex_82.Thm_QEC_Coding_FiniteSymplectic_form_apply
import Theorems.hex_54.hex_a4.Thm_QEC_Coding_PauliErrorPath_accumulate_nil
import Theorems.hex_35.hex_69.Thm_QEC_Coding_PauliErrorPath_accumulate_singleton
import Theorems.hex_86.hex_3a.Thm_QEC_Coding_PauliErrorPath_append_increments
import Theorems.hex_e6.hex_b5.Thm_QEC_Coding_PauliErrorPath_endpoint_empty
import Theorems.hex_a5.hex_61.Thm_QEC_Coding_PauliErrorPath_endpoint_reverse
import Theorems.hex_7e.hex_e9.Thm_QEC_Coding_PauliErrorPath_endpoint_singleton
import Theorems.hex_8c.hex_20.Thm_QEC_Coding_PauliErrorPath_endpoint_take
import Theorems.hex_c4.hex_4b.Thm_QEC_Coding_PauliErrorPath_reverse_increments
import Theorems.hex_13.hex_39.Thm_QEC_Coding_PauliErrorPath_stateAt_length
import Theorems.hex_14.hex_dd.Thm_QEC_Coding_PauliErrorPath_stateAt_zero
import Theorems.hex_78.hex_b4.Thm_QEC_Coding_PauliErrorPath_states_getLast_eq_some
import Theorems.hex_dd.hex_f3.Thm_QEC_Coding_PauliErrorPath_states_head_eq_some
import Theorems.hex_0f.hex_eb.Thm_QEC_Coding_PauliErrorPath_states_length
import Theorems.hex_c4.hex_7f.Thm_QEC_Coding_PauliErrorPath_take_increments
import Theorems.hex_1c.hex_8f.Thm_QEC_Coding_PauliSymplectic_binaryPauliKrausFamily_operator
import Theorems.hex_08.hex_15.Thm_QEC_Coding_PeriodicCubical4_BinarySquare_mem_emptyRows
import Theorems.hex_cb.hex_ce.Thm_QEC_Coding_PeriodicCubical4_BinarySquare_mem_fullRows
import Theorems.hex_1e.hex_c7.Thm_QEC_Coding_PeriodicCubical4_dualFullRowCount_zero
import Theorems.hex_ff.hex_27.Thm_QEC_Coding_PeriodicCubical4_dualHorizontalCubeFiber_apply_coord4
import Theorems.hex_3c.hex_9d.Thm_QEC_Coding_PeriodicCubical4_dualLoopLength_dualXYMembrane
import Theorems.hex_70.hex_73.Thm_QEC_Coding_PeriodicCubical4_dualMembraneSweepPath_endpoint
import Theorems.hex_ca.hex_6b.Thm_QEC_Coding_PeriodicCubical4_dualSquareProjection_cellWord_apply
import Theorems.hex_b0.hex_b2.Thm_QEC_Coding_PeriodicCubical4_dualVerticalCubeFiber_apply_coord4
import Theorems.hex_8a.hex_e7.Thm_QEC_Coding_PeriodicCubical4_length_dualMembraneSweepPath_increments
import Theorems.hex_47.hex_56.Thm_QEC_Coding_PeriodicCubical4_length_primalMembraneSweepPath_increments
import Theorems.hex_0d.hex_6f.Thm_QEC_Coding_PeriodicCubical4_primalFullRowCount_zero
import Theorems.hex_b2.hex_57.Thm_QEC_Coding_PeriodicCubical4_primalHorizontalLinkFiber_apply_coord4
import Theorems.hex_73.hex_f6.Thm_QEC_Coding_PeriodicCubical4_primalLoopLength_primalXYMembrane
import Theorems.hex_4b.hex_af.Thm_QEC_Coding_PeriodicCubical4_primalMembraneSweepPath_endpoint
import Theorems.hex_9d.hex_8f.Thm_QEC_Coding_PeriodicCubical4_primalSquareProjection_cellWord_apply
import Theorems.hex_a1.hex_9c.Thm_QEC_Coding_PeriodicCubical4_primalVerticalLinkFiber_apply_coord4
import Theorems.hex_9e.hex_20.Thm_QEC_Coding_PeriodicCubical4_toricHamiltonian_code
import Theorems.hex_c8.hex_d4.Thm_QEC_Coding_PeriodicCubical4_toricHamiltonian_generators
import Theorems.hex_56.hex_42.Thm_QEC_Coding_PeriodicCubical4_toricHamiltonian_term
import Theorems.hex_c0.hex_85.Thm_QEC_Coding_StabilizerCode_BinaryStabilizerPresentation_interactionLength_sym2_mk
import Theorems.hex_45.hex_cc.Thm_QEC_Coding_StabilizerCode_BinaryStabilizerPresentation_mem_interactionsAtLengthAtLeast_iff
import Theorems.hex_63.hex_5a.Thm_QEC_Coding_StabilizerCode_BinaryStabilizerPresentation_sym2_diag_not_mem_fixedGeneratorInteractions
import Theorems.hex_9e.hex_ab.Thm_QEC_Coding_StabilizerCode_BinaryStabilizerPresentation_sym2_mk_mem_fixedGeneratorInteractions_iff_actual_support
import Theorems.hex_1f.hex_70.Thm_QEC_Coding_StabilizerCode_BinaryStabilizerPresentation_sym2_mk_mem_interactionsAtLengthAtLeast_iff
import Theorems.hex_ce.hex_b5.Thm_QEC_Coding_StabilizerCode_LocalStabilizerHamiltonian_StripGeometry_firstParity_cons_cons
import Theorems.hex_c7.hex_22.Thm_QEC_Coding_StabilizerCode_LocalStabilizerHamiltonian_StripGeometry_firstParity_nil
import Theorems.hex_7e.hex_3c.Thm_QEC_Coding_StabilizerCode_LocalStabilizerHamiltonian_StripGeometry_firstParity_singleton
import Theorems.hex_92.hex_93.Thm_QEC_Coding_StabilizerCode_LocalStabilizerHamiltonian_StripGeometry_length_rowMajorExactPath_increments
import Theorems.hex_9f.hex_3d.Thm_QEC_Coding_StabilizerCode_LocalStabilizerHamiltonian_StripGeometry_mem_movingFrontier_iff
import Theorems.hex_fe.hex_e3.Thm_QEC_Coding_StabilizerCode_LocalStabilizerHamiltonian_StripGeometry_mem_openHorizontalInterval_iff
import Theorems.hex_58.hex_e3.Thm_QEC_Coding_StabilizerCode_LocalStabilizerHamiltonian_StripGeometry_mem_openVerticalInterval_iff
import Theorems.hex_29.hex_02.Thm_QEC_Coding_StabilizerCode_LocalStabilizerHamiltonian_StripGeometry_mem_periodicHorizontalInterval_iff
import Theorems.hex_61.hex_b4.Thm_QEC_Coding_StabilizerCode_LocalStabilizerHamiltonian_StripGeometry_mem_periodicVerticalInterval_iff
import Theorems.hex_cc.hex_75.Thm_QEC_Coding_StabilizerCode_LocalStabilizerHamiltonian_StripGeometry_mem_rowMajorPrefix_iff
import Theorems.hex_5f.hex_ba.Thm_QEC_Coding_StabilizerCode_LocalStabilizerHamiltonian_StripGeometry_mem_seamFrontier_iff
import Theorems.hex_05.hex_4e.Thm_QEC_Coding_StabilizerCode_LocalStabilizerHamiltonian_StripGeometry_rowMajorExactPath_endpoint
import Theorems.hex_86.hex_5f.Thm_QEC_Coding_StabilizerCode_LocalStabilizerHamiltonian_StripGeometry_secondParity_cons_cons
import Theorems.hex_8e.hex_29.Thm_QEC_Coding_StabilizerCode_LocalStabilizerHamiltonian_StripGeometry_secondParity_nil
import Theorems.hex_7d.hex_13.Thm_QEC_Coding_StabilizerCode_LocalStabilizerHamiltonian_StripGeometry_secondParity_singleton
import Theorems.hex_a7.hex_21.Thm_QEC_Coding_StabilizerCode_LocalStabilizerHamiltonian_btExcessEnergy_binaryDagger
import Theorems.hex_a3.hex_dd.Thm_QEC_Coding_StabilizerCode_LocalStabilizerHamiltonian_btExcessEnergy_binaryOne
import Theorems.hex_4a.hex_89.Thm_QEC_Coding_StabilizerCode_LocalStabilizerHamiltonian_generatorOperator_adjoint_eq_self
import Theorems.hex_1e.hex_6a.Thm_QEC_Coding_StabilizerCode_LocalStabilizerHamiltonian_generatorSupport_eq_support
import Theorems.hex_8b.hex_6c.Thm_QEC_Coding_StabilizerCode_LocalStabilizerHamiltonian_length_alternatingWidths
import Theorems.hex_c7.hex_28.Thm_QEC_Coding_StabilizerCode_LocalStabilizerHamiltonian_mem_regionUnion_iff
import Theorems.hex_d9.hex_af.Thm_QEC_Coding_StabilizerCode_LocalStabilizerHamiltonian_mem_syndromeSupport
import Theorems.hex_6b.hex_f8.Thm_QEC_Coding_StabilizerCode_LocalStabilizerHamiltonian_mem_violatedGenerators
import Theorems.hex_d7.hex_3f.Thm_QEC_Coding_StabilizerCode_LocalStabilizerHamiltonian_pathHeight_empty
import Theorems.hex_fa.hex_d8.Thm_QEC_Coding_StabilizerCode_LocalStabilizerHamiltonian_sum_alternatingWidths
import Theorems.hex_cf.hex_ec.Thm_QEC_Coding_StabilizerCode_LocalStabilizerHamiltonian_syndromeSupport_binaryOne
import Theorems.hex_b3.hex_84.Thm_QEC_Coding_StabilizerCode_LocalStabilizerHamiltonian_syndromeWeight_binaryOne
import Theorems.hex_fd.hex_82.Thm_QEC_Coding_StabilizerCode_LocalStabilizerHamiltonian_term_adjoint_eq_self
import Theorems.hex_28.hex_57.Thm_QEC_Coding_StabilizerCode_LocalStabilizerHamiltonian_unitDefectEnergy_binaryOne
import Theorems.hex_3c.hex_2b.Thm_QEC_Coding_StabilizerCode_LocalStabilizerHamiltonian_violatedGenerators_binaryDagger
import Theorems.hex_6f.hex_76.Thm_QEC_Coding_StabilizerCode_LocalStabilizerHamiltonian_violatedGenerators_binaryOne
import Theorems.hex_c4.hex_f5.Thm_QEC_Locality_MarkedSeparatorSpine_exposedSide_stop
import Theorems.hex_4d.hex_a2.Thm_QEC_Locality_NoEdgeBetween_symm
import Theorems.hex_35.hex_29.Thm_QEC_Locality_UnitSeparatedEmbedding2D_mem_gridCellQubits_iff
import Theorems.hex_96.hex_14.Thm_QEC_Locality_UnitSeparatedEmbedding2D_mem_gridOccupiedCells_iff
import Theorems.hex_27.hex_68.Thm_QEC_Locality_UnitSeparatedEmbedding2D_mem_qubitsInRectangle_iff
import Theorems.hex_78.hex_fd.Thm_QEC_Locality_centeredRectangleClippedGrowthRadius_zero
import Theorems.hex_43.hex_40.Thm_QEC_Locality_mem_centeredRectangleQubits_iff
import Theorems.hex_b8.hex_cf.Thm_QEC_Locality_mem_longInteractionEndpointQubits_iff
import Theorems.hex_7a.hex_45.Thm_QEC_Locality_mem_longNeighborsOf_iff
import Theorems.hex_3d.hex_e8.Thm_QEC_Locality_mem_squareQubits_iff
import Theorems.hex_c9.hex_3a.Thm_QEC_Locality_squareGrowthRadius_succ_sub
import Theorems.hex_11.hex_7e.Thm_QEC_Locality_squareGrowthRadius_zero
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
attribute [local simp] QEC.Bounds.BPTCommutingProjectorModel.mem_regionSubsystem_selected_iff
attribute [local simp] QEC.Bounds.BPTCommutingProjectorModel.regionSubsystem_selected
attribute [local simp] QEC.Coding.ChainComplexData.pureZLogicalQuotientEquivMiddleHomology_mk
attribute [local simp] QEC.Coding.FiniteSymplectic.form_apply
attribute [local simp] QEC.Coding.PauliErrorPath.accumulate_nil
attribute [local simp] QEC.Coding.PauliErrorPath.accumulate_singleton
attribute [local simp] QEC.Coding.PauliErrorPath.append_increments
attribute [local simp] QEC.Coding.PauliErrorPath.endpoint_empty
attribute [local simp] QEC.Coding.PauliErrorPath.endpoint_reverse
attribute [local simp] QEC.Coding.PauliErrorPath.endpoint_singleton
attribute [local simp] QEC.Coding.PauliErrorPath.endpoint_take
attribute [local simp] QEC.Coding.PauliErrorPath.reverse_increments
attribute [local simp] QEC.Coding.PauliErrorPath.stateAt_length
attribute [local simp] QEC.Coding.PauliErrorPath.stateAt_zero
attribute [local simp] QEC.Coding.PauliErrorPath.states_getLast_eq_some
attribute [local simp] QEC.Coding.PauliErrorPath.states_head_eq_some
attribute [local simp] QEC.Coding.PauliErrorPath.states_length
attribute [local simp] QEC.Coding.PauliErrorPath.take_increments
attribute [local simp] QEC.Coding.PauliSymplectic.binaryPauliKrausFamily_operator
attribute [local simp] QEC.Coding.PeriodicCubical4.BinarySquare.mem_emptyRows
attribute [local simp] QEC.Coding.PeriodicCubical4.BinarySquare.mem_fullRows
attribute [local simp] QEC.Coding.PeriodicCubical4.dualFullRowCount_zero
attribute [local simp] QEC.Coding.PeriodicCubical4.dualHorizontalCubeFiber_apply_coord4
attribute [local simp] QEC.Coding.PeriodicCubical4.dualLoopLength_dualXYMembrane
attribute [local simp] QEC.Coding.PeriodicCubical4.dualMembraneSweepPath_endpoint
attribute [local simp] QEC.Coding.PeriodicCubical4.dualSquareProjection_cellWord_apply
attribute [local simp] QEC.Coding.PeriodicCubical4.dualVerticalCubeFiber_apply_coord4
attribute [local simp] QEC.Coding.PeriodicCubical4.length_dualMembraneSweepPath_increments
attribute [local simp] QEC.Coding.PeriodicCubical4.length_primalMembraneSweepPath_increments
attribute [local simp] QEC.Coding.PeriodicCubical4.primalFullRowCount_zero
attribute [local simp] QEC.Coding.PeriodicCubical4.primalHorizontalLinkFiber_apply_coord4
attribute [local simp] QEC.Coding.PeriodicCubical4.primalLoopLength_primalXYMembrane
attribute [local simp] QEC.Coding.PeriodicCubical4.primalMembraneSweepPath_endpoint
attribute [local simp] QEC.Coding.PeriodicCubical4.primalSquareProjection_cellWord_apply
attribute [local simp] QEC.Coding.PeriodicCubical4.primalVerticalLinkFiber_apply_coord4
attribute [local simp] QEC.Coding.PeriodicCubical4.toricHamiltonian_code
attribute [local simp] QEC.Coding.PeriodicCubical4.toricHamiltonian_generators
attribute [local simp] QEC.Coding.PeriodicCubical4.toricHamiltonian_term
attribute [local simp] QEC.Coding.StabilizerCode.BinaryStabilizerPresentation.interactionLength_sym2_mk
attribute [local simp] QEC.Coding.StabilizerCode.BinaryStabilizerPresentation.mem_interactionsAtLengthAtLeast_iff
attribute [local simp] QEC.Coding.StabilizerCode.BinaryStabilizerPresentation.sym2_diag_not_mem_fixedGeneratorInteractions
attribute [local simp] QEC.Coding.StabilizerCode.BinaryStabilizerPresentation.sym2_mk_mem_fixedGeneratorInteractions_iff_actual_support
attribute [local simp] QEC.Coding.StabilizerCode.BinaryStabilizerPresentation.sym2_mk_mem_interactionsAtLengthAtLeast_iff
attribute [local simp] QEC.Coding.StabilizerCode.LocalStabilizerHamiltonian.StripGeometry.firstParity_cons_cons
attribute [local simp] QEC.Coding.StabilizerCode.LocalStabilizerHamiltonian.StripGeometry.firstParity_nil
attribute [local simp] QEC.Coding.StabilizerCode.LocalStabilizerHamiltonian.StripGeometry.firstParity_singleton
attribute [local simp] QEC.Coding.StabilizerCode.LocalStabilizerHamiltonian.StripGeometry.length_rowMajorExactPath_increments
attribute [local simp] QEC.Coding.StabilizerCode.LocalStabilizerHamiltonian.StripGeometry.mem_movingFrontier_iff
attribute [local simp] QEC.Coding.StabilizerCode.LocalStabilizerHamiltonian.StripGeometry.mem_openHorizontalInterval_iff
attribute [local simp] QEC.Coding.StabilizerCode.LocalStabilizerHamiltonian.StripGeometry.mem_openVerticalInterval_iff
attribute [local simp] QEC.Coding.StabilizerCode.LocalStabilizerHamiltonian.StripGeometry.mem_periodicHorizontalInterval_iff
attribute [local simp] QEC.Coding.StabilizerCode.LocalStabilizerHamiltonian.StripGeometry.mem_periodicVerticalInterval_iff
attribute [local simp] QEC.Coding.StabilizerCode.LocalStabilizerHamiltonian.StripGeometry.mem_rowMajorPrefix_iff
attribute [local simp] QEC.Coding.StabilizerCode.LocalStabilizerHamiltonian.StripGeometry.mem_seamFrontier_iff
attribute [local simp] QEC.Coding.StabilizerCode.LocalStabilizerHamiltonian.StripGeometry.rowMajorExactPath_endpoint
attribute [local simp] QEC.Coding.StabilizerCode.LocalStabilizerHamiltonian.StripGeometry.secondParity_cons_cons
attribute [local simp] QEC.Coding.StabilizerCode.LocalStabilizerHamiltonian.StripGeometry.secondParity_nil
attribute [local simp] QEC.Coding.StabilizerCode.LocalStabilizerHamiltonian.StripGeometry.secondParity_singleton
attribute [local simp] QEC.Coding.StabilizerCode.LocalStabilizerHamiltonian.btExcessEnergy_binaryDagger
attribute [local simp] QEC.Coding.StabilizerCode.LocalStabilizerHamiltonian.btExcessEnergy_binaryOne
attribute [local simp] QEC.Coding.StabilizerCode.LocalStabilizerHamiltonian.generatorOperator_adjoint_eq_self
attribute [local simp] QEC.Coding.StabilizerCode.LocalStabilizerHamiltonian.generatorSupport_eq_support
attribute [local simp] QEC.Coding.StabilizerCode.LocalStabilizerHamiltonian.length_alternatingWidths
attribute [local simp] QEC.Coding.StabilizerCode.LocalStabilizerHamiltonian.mem_regionUnion_iff
attribute [local simp] QEC.Coding.StabilizerCode.LocalStabilizerHamiltonian.mem_syndromeSupport
attribute [local simp] QEC.Coding.StabilizerCode.LocalStabilizerHamiltonian.mem_violatedGenerators
attribute [local simp] QEC.Coding.StabilizerCode.LocalStabilizerHamiltonian.pathHeight_empty
attribute [local simp] QEC.Coding.StabilizerCode.LocalStabilizerHamiltonian.sum_alternatingWidths
attribute [local simp] QEC.Coding.StabilizerCode.LocalStabilizerHamiltonian.syndromeSupport_binaryOne
attribute [local simp] QEC.Coding.StabilizerCode.LocalStabilizerHamiltonian.syndromeWeight_binaryOne
attribute [local simp] QEC.Coding.StabilizerCode.LocalStabilizerHamiltonian.term_adjoint_eq_self
attribute [local simp] QEC.Coding.StabilizerCode.LocalStabilizerHamiltonian.unitDefectEnergy_binaryOne
attribute [local simp] QEC.Coding.StabilizerCode.LocalStabilizerHamiltonian.violatedGenerators_binaryDagger
attribute [local simp] QEC.Coding.StabilizerCode.LocalStabilizerHamiltonian.violatedGenerators_binaryOne
attribute [local simp] QEC.Locality.MarkedSeparatorSpine.exposedSide_stop
attribute [local simp] QEC.Locality.UnitSeparatedEmbedding2D.mem_gridCellQubits_iff
attribute [local simp] QEC.Locality.UnitSeparatedEmbedding2D.mem_gridOccupiedCells_iff
attribute [local simp] QEC.Locality.UnitSeparatedEmbedding2D.mem_qubitsInRectangle_iff
attribute [local simp] QEC.Locality.centeredRectangleClippedGrowthRadius_zero
attribute [local simp] QEC.Locality.mem_centeredRectangleQubits_iff
attribute [local simp] QEC.Locality.mem_longInteractionEndpointQubits_iff
attribute [local simp] QEC.Locality.mem_longNeighborsOf_iff
attribute [local simp] QEC.Locality.mem_squareQubits_iff
attribute [local simp] QEC.Locality.squareGrowthRadius_succ_sub
attribute [local simp] QEC.Locality.squareGrowthRadius_zero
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


set_option autoImplicit false
noncomputable section
namespace QEC.Coding.PeriodicCubical4
open scoped Classical BigOperators
open PauliSymplectic StabilizerCode.LocalStabilizerHamiltonian
def planeAxisFrame : Plane -> Axis -> Axis
  | .xy, a => a
  | .xz, .x => .x
  | .xz, .y => .z
  | .xz, .z => .y
  | .xz, .w => .w
  | .xw, .x => .x
  | .xw, .y => .w
  | .xw, .z => .z
  | .xw, .w => .y
  | .yz, .x => .z
  | .yz, .y => .y
  | .yz, .z => .x
  | .yz, .w => .w
  | .yw, .x => .w
  | .yw, .y => .y
  | .yw, .z => .z
  | .yw, .w => .x
  | .zw, .x => .z
  | .zw, .y => .w
  | .zw, .z => .x
  | .zw, .w => .y
@[simp] theorem planeAxisFrame_involutive (p : Plane) (a : Axis) :
    planeAxisFrame p (planeAxisFrame p a) = a := by
  cases p <;> cases a <;> rfl
def planeAxisEquiv (p : Plane) : Axis ≃ Axis where
  toFun := planeAxisFrame p
  invFun := planeAxisFrame p
  left_inv := planeAxisFrame_involutive p
  right_inv := planeAxisFrame_involutive p
def planeFrame : Plane -> Plane -> Plane
  | .xy, q => q
  | .xz, .xy => .xz
  | .xz, .xz => .xy
  | .xz, .xw => .xw
  | .xz, .yz => .yz
  | .xz, .yw => .zw
  | .xz, .zw => .yw
  | .xw, .xy => .xw
  | .xw, .xz => .xz
  | .xw, .xw => .xy
  | .xw, .yz => .zw
  | .xw, .yw => .yw
  | .xw, .zw => .yz
  | .yz, .xy => .yz
  | .yz, .xz => .xz
  | .yz, .xw => .zw
  | .yz, .yz => .xy
  | .yz, .yw => .yw
  | .yz, .zw => .xw
  | .yw, .xy => .yw
  | .yw, .xz => .zw
  | .yw, .xw => .xw
  | .yw, .yz => .yz
  | .yw, .yw => .xy
  | .yw, .zw => .xz
  | .zw, .xy => .zw
  | .zw, .xz => .xz
  | .zw, .xw => .yz
  | .zw, .yz => .xw
  | .zw, .yw => .yw
  | .zw, .zw => .xy
@[simp] theorem planeFrame_xy (p : Plane) : planeFrame p .xy = p := by
  cases p <;> rfl
@[simp] theorem planeFrame_involutive (p q : Plane) :
    planeFrame p (planeFrame p q) = q := by
  cases p <;> cases q <;> rfl
def planeEquiv (p : Plane) : Plane ≃ Plane where
  toFun := planeFrame p
  invFun := planeFrame p
  left_inv := planeFrame_involutive p
  right_inv := planeFrame_involutive p
def volumeFrame : Plane -> Volume -> Volume
  | .xy, v => v
  | .xz, .xyz => .xyz
  | .xz, .xyw => .xzw
  | .xz, .xzw => .xyw
  | .xz, .yzw => .yzw
  | .xw, .xyz => .xzw
  | .xw, .xyw => .xyw
  | .xw, .xzw => .xyz
  | .xw, .yzw => .yzw
  | .yz, .xyz => .xyz
  | .yz, .xyw => .yzw
  | .yz, .xzw => .xzw
  | .yz, .yzw => .xyw
  | .yw, .xyz => .yzw
  | .yw, .xyw => .xyw
  | .yw, .xzw => .xzw
  | .yw, .yzw => .xyz
  | .zw, .xyz => .xzw
  | .zw, .xyw => .yzw
  | .zw, .xzw => .xyz
  | .zw, .yzw => .xyw
@[simp] theorem volumeFrame_involutive (p : Plane) (v : Volume) :
    volumeFrame p (volumeFrame p v) = v := by
  cases p <;> cases v <;> rfl
def volumeEquiv (p : Plane) : Volume ≃ Volume where
  toFun := volumeFrame p
  invFun := volumeFrame p
  left_inv := volumeFrame_involutive p
  right_inv := volumeFrame_involutive p
def frameCoord {L : Nat} (p : Plane) (c : Coord L) : Coord L :=
  fun a => c (planeAxisFrame p a)
@[simp] theorem frameCoord_apply {L : Nat} (p : Plane) (c : Coord L) (a : Axis) :
    frameCoord p c a = c (planeAxisFrame p a) := rfl
@[simp] theorem frameCoord_involutive {L : Nat} (p : Plane) (c : Coord L) :
    frameCoord p (frameCoord p c) = c := by
  funext a
  simp [frameCoord]
def coordEquiv {L : Nat} (p : Plane) : Coord L ≃ Coord L where
  toFun := frameCoord p
  invFun := frameCoord p
  left_inv := frameCoord_involutive p
  right_inv := frameCoord_involutive p
@[simp] theorem frameCoord_shift {L : Nat} (p : Plane) (c : Coord L) (a : Axis) :
    frameCoord p (shift c a) = shift (frameCoord p c) (planeAxisFrame p a) := by
  funext b
  cases p <;> cases a <;> cases b <;> simp [frameCoord, shift, planeAxisFrame]
def frameLink {L : Nat} (p : Plane) (e : Link L) : Link L :=
  (frameCoord p e.1, planeAxisFrame p e.2)
def framePlaquette {L : Nat} (p : Plane) (q : Plaquette L) : Plaquette L :=
  (frameCoord p q.1, planeFrame p q.2)
def frameCube {L : Nat} (p : Plane) (c : Cube L) : Cube L :=
  (frameCoord p c.1, volumeFrame p c.2)
@[simp] theorem frameLink_involutive {L : Nat} (p : Plane) (e : Link L) :
    frameLink p (frameLink p e) = e := by
  rcases e with ⟨c, a⟩
  simp [frameLink]
@[simp] theorem framePlaquette_involutive {L : Nat} (p : Plane) (q : Plaquette L) :
    framePlaquette p (framePlaquette p q) = q := by
  rcases q with ⟨c, r⟩
  simp [framePlaquette]
@[simp] theorem frameCube_involutive {L : Nat} (p : Plane) (c : Cube L) :
    frameCube p (frameCube p c) = c := by
  rcases c with ⟨x, v⟩
  simp [frameCube]
def linkEquiv {L : Nat} (p : Plane) : Link L ≃ Link L where
  toFun := frameLink p
  invFun := frameLink p
  left_inv := frameLink_involutive p
  right_inv := frameLink_involutive p
def plaquetteEquiv {L : Nat} (p : Plane) : Plaquette L ≃ Plaquette L where
  toFun := framePlaquette p
  invFun := framePlaquette p
  left_inv := framePlaquette_involutive p
  right_inv := framePlaquette_involutive p
def cubeEquiv {L : Nat} (p : Plane) : Cube L ≃ Cube L where
  toFun := frameCube p
  invFun := frameCube p
  left_inv := frameCube_involutive p
  right_inv := frameCube_involutive p
def wordReindex {alpha beta : Type*} [Fintype alpha] [Fintype beta]
    (e : alpha ≃ beta) : Word (ZMod 2) alpha ≃ₗ[ZMod 2] Word (ZMod 2) beta where
  toFun m b := m (e.symm b)
  invFun n a := n (e a)
  left_inv m := by funext a; simp
  right_inv n := by funext b; simp
  map_add' x y := by funext b; rfl
  map_smul' r x := by funext b; rfl
@[simp] theorem wordReindex_cellWord {alpha beta : Type*}
    [Fintype alpha] [Fintype beta] [DecidableEq alpha] [DecidableEq beta]
    (e : alpha ≃ beta) (a : alpha) :
    wordReindex e (cellWord a) = cellWord (e a) := by
  ext b
  simp [wordReindex, cellWord, Pi.single_apply, e.symm_apply_eq]
@[simp] theorem wordReindex_single {alpha beta : Type*}
    [Fintype alpha] [Fintype beta] [DecidableEq alpha] [DecidableEq beta]
    (e : alpha ≃ beta) (a : alpha) (r : ZMod 2) :
    wordReindex e (Pi.single a r) = Pi.single (e a) r := by
  ext b
  simp [wordReindex, Pi.single_apply, e.symm_apply_eq]
abbrev frameLinkWord {L : Nat} [NeZero L] (p : Plane) :=
  wordReindex (linkEquiv (L := L) p)
abbrev framePlaquetteWord {L : Nat} [NeZero L] (p : Plane) :=
  wordReindex (plaquetteEquiv (L := L) p)
abbrev frameCubeWord {L : Nat} [NeZero L] (p : Plane) :=
  wordReindex (cubeEquiv (L := L) p)
@[simp] theorem framePlaquetteWord_apply {L : Nat} [NeZero L]
    (p : Plane) (m : Word (ZMod 2) (Plaquette L)) (q : Plaquette L) :
    framePlaquetteWord p m q = m (framePlaquette p q) := by
  rfl
@[simp] theorem frameLinkWord_cellWord {L : Nat} [NeZero L]
    (p : Plane) (e : Link L) :
    frameLinkWord p (cellWord e) = cellWord (frameLink p e) := by
  exact wordReindex_cellWord (linkEquiv p) e
@[simp] theorem framePlaquetteWord_cellWord {L : Nat} [NeZero L]
    (p : Plane) (q : Plaquette L) :
    framePlaquetteWord p (cellWord q) = cellWord (framePlaquette p q) := by
  exact wordReindex_cellWord (plaquetteEquiv p) q
@[simp] theorem frameCubeWord_cellWord {L : Nat} [NeZero L]
    (p : Plane) (c : Cube L) :
    frameCubeWord p (cellWord c) = cellWord (frameCube p c) := by
  exact wordReindex_cellWord (cubeEquiv p) c
set_option maxHeartbeats 1000000
def frameBinary {L : Nat} [NeZero L] (p : Plane)
    (E : Binary (Plaquette L)) : Binary (Plaquette L) :=
  { phase := E.phase
    vector :=
      { xPart := framePlaquetteWord p E.vector.xPart
        zPart := framePlaquetteWord p E.vector.zPart } }
@[simp] theorem frameBinary_phase {L : Nat} [NeZero L]
    (p : Plane) (E : Binary (Plaquette L)) :
    (frameBinary p E).phase = E.phase := rfl
@[simp] theorem frameBinary_xPart {L : Nat} [NeZero L]
    (p : Plane) (E : Binary (Plaquette L)) :
    (frameBinary p E).vector.xPart = framePlaquetteWord p E.vector.xPart := rfl
@[simp] theorem frameBinary_zPart {L : Nat} [NeZero L]
    (p : Plane) (E : Binary (Plaquette L)) :
    (frameBinary p E).vector.zPart = framePlaquetteWord p E.vector.zPart := rfl
@[simp] theorem framePlaquetteWord_involutive {L : Nat} [NeZero L]
    (p : Plane) (m : Word (ZMod 2) (Plaquette L)) :
    framePlaquetteWord p (framePlaquetteWord p m) = m := by
  ext q
  simp [framePlaquetteWord_apply]
@[simp] theorem frameBinary_involutive {L : Nat} [NeZero L]
    (p : Plane) (E : Binary (Plaquette L)) :
    frameBinary p (frameBinary p E) = E := by
  rcases E with ⟨phase, vector⟩
  rcases vector with ⟨x, z⟩
  simp [frameBinary]
@[simp] theorem frameBinary_binaryOne {L : Nat} [NeZero L] (p : Plane) :
    frameBinary p (binaryOne (ι := Plaquette L)) = binaryOne := by
  rfl
@[simp] theorem frameBinary_cssXCheck {L : Nat} [NeZero L]
    (p : Plane) (x : Word (ZMod 2) (Plaquette L)) :
    frameBinary p (cssXCheck x) = cssXCheck (framePlaquetteWord p x) := by
  rfl
@[simp] theorem frameBinary_cssZCheck {L : Nat} [NeZero L]
    (p : Plane) (z : Word (ZMod 2) (Plaquette L)) :
    frameBinary p (cssZCheck z) = cssZCheck (framePlaquetteWord p z) := by
  rfl
@[simp] theorem mem_support_frameBinary {L : Nat} [NeZero L]
    (p : Plane) (E : Binary (Plaquette L)) (q : Plaquette L) :
    q ∈ support (frameBinary p E) ↔ framePlaquette p q ∈ support E := by
  simp [support, xSupport, zSupport, binarySupport, frameBinary,
    framePlaquetteWord_apply]
theorem weight_frameBinary {L : Nat} [NeZero L]
    (p : Plane) (E : Binary (Plaquette L)) :
    weight (frameBinary p E) = weight E := by
  classical
  let supportEquiv :
      {q // q ∈ support (frameBinary p E)} ≃ {q // q ∈ support E} :=
    { toFun := fun q => ⟨framePlaquette p q.1, by
          exact (mem_support_frameBinary p E q.1).mp q.2⟩
      invFun := fun q => ⟨framePlaquette p q.1, by
          apply (mem_support_frameBinary p E (framePlaquette p q.1)).mpr
          simpa using q.2⟩
      left_inv := by intro q; exact Subtype.ext (framePlaquette_involutive p q.1)
      right_inv := by intro q; exact Subtype.ext (framePlaquette_involutive p q.1) }
  simpa only [weight, Fintype.card_coe] using Fintype.card_congr supportEquiv
def frameGeneratorIndex {L : Nat} (p : Plane) :
    Sum (Link L) (Cube L) -> Sum (Link L) (Cube L)
  | .inl e => .inl (frameLink p e)
  | .inr c => .inr (frameCube p c)
@[simp] theorem frameGeneratorIndex_involutive {L : Nat}
    (p : Plane) (j : Sum (Link L) (Cube L)) :
    frameGeneratorIndex p (frameGeneratorIndex p j) = j := by
  cases j <;> simp [frameGeneratorIndex]
def generatorIndexEquiv {L : Nat} (p : Plane) :
    Sum (Link L) (Cube L) ≃ Sum (Link L) (Cube L) where
  toFun := frameGeneratorIndex p
  invFun := frameGeneratorIndex p
  left_inv := frameGeneratorIndex_involutive p
  right_inv := frameGeneratorIndex_involutive p
def framePath {L : Nat} [NeZero L] (p : Plane)
    (gamma : PauliErrorPath (ι := Plaquette L)) :
    PauliErrorPath (ι := Plaquette L) where
  increments := gamma.increments.map (frameBinary p)
  step_weight_le_one := by
    intro step hstep
    rw [List.mem_map] at hstep
    obtain ⟨original, horiginal, rfl⟩ := hstep
    rw [weight_frameBinary]
    exact gamma.step_weight_le_one original horiginal
def primalCoordinateMembrane {L : Nat} [NeZero L]
    (p : Plane) (u v : ZMod L) : Word (ZMod 2) (Plaquette L) :=
  framePlaquetteWord p (primalXYMembrane u v)
def dualCoordinateMembrane {L : Nat} [NeZero L]
    (p : Plane) (u v : ZMod L) : Word (ZMod 2) (Plaquette L) :=
  framePlaquetteWord p (dualXYMembrane u v)
abbrev MembraneSector := {s : Finset Plane // s.Nonempty}
def primalSectorMembrane {L : Nat} [NeZero L] (s : MembraneSector) :
    Word (ZMod 2) (Plaquette L) :=
  ∑ p ∈ s.1, primalCoordinateMembrane p 0 0
def dualSectorMembrane {L : Nat} [NeZero L] (s : MembraneSector) :
    Word (ZMod 2) (Plaquette L) :=
  ∑ p ∈ s.1, dualCoordinateMembrane p 0 0
def HasPrimalSectorEndpoint {L : Nat} [NeZero L]
    (gamma : PauliErrorPath (ι := Plaquette L)) (s : MembraneSector) : Prop :=
  ∃ c : Word (ZMod 2) (Cube L),
    gamma.endpoint.vector.zPart = primalSectorMembrane s + boundary3 c
def HasDualSectorEndpoint {L : Nat} [NeZero L]
    (gamma : PauliErrorPath (ι := Plaquette L)) (s : MembraneSector) : Prop :=
  ∃ e : Word (ZMod 2) (Link L),
    gamma.endpoint.vector.xPart =
      dualSectorMembrane s + wordLinearMapTranspose boundary2 e
def appendMembranePaths {L : Nat} [NeZero L] [Fact (1 < L)] :
    List (PauliErrorPath (ι := Plaquette L)) → PauliErrorPath (ι := Plaquette L)
  | [] => PauliErrorPath.empty
  | gamma :: rest => gamma.append (appendMembranePaths rest)
def primalCoordinateSweepPath {L : Nat} [NeZero L] [Fact (1 < L)] (p : Plane) :
    PauliErrorPath (ι := Plaquette L) :=
  framePath p (primalMembraneSweepPath 0 0)
def dualCoordinateSweepPath {L : Nat} [NeZero L] [Fact (1 < L)] (p : Plane) :
    PauliErrorPath (ι := Plaquette L) :=
  framePath p (dualMembraneSweepPath 0 0)
def primalSectorSweepPath {L : Nat} [NeZero L] [Fact (1 < L)]
    (s : MembraneSector) :
    PauliErrorPath (ι := Plaquette L) :=
  appendMembranePaths
    (s.1.toList.map (primalCoordinateSweepPath (L := L)))
def dualSectorSweepPath {L : Nat} [NeZero L] [Fact (1 < L)]
    (s : MembraneSector) :
    PauliErrorPath (ι := Plaquette L) :=
  appendMembranePaths
    (s.1.toList.map (dualCoordinateSweepPath (L := L)))
set_option maxHeartbeats 200000
section
variable {L : Nat} [NeZero L] [Fact (1 < L)]
end
end QEC.Coding.PeriodicCubical4


