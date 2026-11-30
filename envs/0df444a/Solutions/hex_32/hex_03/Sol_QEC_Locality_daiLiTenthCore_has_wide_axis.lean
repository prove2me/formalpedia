-- Prove2me | solution 1 for QEC.Locality.daiLiTenthCore_has_wide_axis
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-06T14:38:08.762848+00:00
-- url     : https://prove2.me/submissions/99e04ec9-1c17-4af2-bb0f-3752a832b649

import Definitions.hex_a3.hex_97.Def_QEC_Locality_OptimalTradeoff_RecursivePartition
import Definitions.hex_cf.hex_3f.Def_QEC_Locality_OptimalTradeoff_BadSquareSubdivision
import Definitions.hex_dd.hex_7d.Def_QEC_Locality_CorrectableRegions_TwoCorrectableRegionsDimension
import Definitions.hex_62.hex_38.Def_QEC_Locality_OptimalTradeoff_LargeDistanceSeparator
import Theorems.hex_05.hex_25.Thm_QEC_Locality_three_mul_region_card_lt_five_mul_daiLiTenthCore_card
import Theorems.hex_28.hex_3e.Thm_QEC_Locality_mem_daiLiTenthCore_rectangle
import Theorems.hex_5a.hex_ba.Thm_QEC_Coding_ChainComplexData_pureZLogicalQuotientEquivMiddleHomology_mk
import Theorems.hex_1b.hex_82.Thm_QEC_Coding_FiniteSymplectic_form_apply
import Theorems.hex_1c.hex_8f.Thm_QEC_Coding_PauliSymplectic_binaryPauliKrausFamily_operator
import Theorems.hex_c0.hex_85.Thm_QEC_Coding_StabilizerCode_BinaryStabilizerPresentation_interactionLength_sym2_mk
import Theorems.hex_45.hex_cc.Thm_QEC_Coding_StabilizerCode_BinaryStabilizerPresentation_mem_interactionsAtLengthAtLeast_iff
import Theorems.hex_63.hex_5a.Thm_QEC_Coding_StabilizerCode_BinaryStabilizerPresentation_sym2_diag_not_mem_fixedGeneratorInteractions
import Theorems.hex_9e.hex_ab.Thm_QEC_Coding_StabilizerCode_BinaryStabilizerPresentation_sym2_mk_mem_fixedGeneratorInteractions_iff_actual_support
import Theorems.hex_1f.hex_70.Thm_QEC_Coding_StabilizerCode_BinaryStabilizerPresentation_sym2_mk_mem_interactionsAtLengthAtLeast_iff
import Theorems.hex_35.hex_29.Thm_QEC_Locality_UnitSeparatedEmbedding2D_mem_gridCellQubits_iff
import Theorems.hex_96.hex_14.Thm_QEC_Locality_UnitSeparatedEmbedding2D_mem_gridOccupiedCells_iff
import Theorems.hex_27.hex_68.Thm_QEC_Locality_UnitSeparatedEmbedding2D_mem_qubitsInRectangle_iff
import Theorems.hex_78.hex_fd.Thm_QEC_Locality_centeredRectangleClippedGrowthRadius_zero
import Theorems.hex_43.hex_40.Thm_QEC_Locality_mem_centeredRectangleQubits_iff
import Theorems.hex_b8.hex_cf.Thm_QEC_Locality_mem_longInteractionEndpointQubits_iff
import Theorems.hex_7a.hex_45.Thm_QEC_Locality_mem_longNeighborsOf_iff
import Theorems.hex_3d.hex_e8.Thm_QEC_Locality_mem_squareQubits_iff
import Theorems.hex_87.hex_13.Thm_QEC_Locality_one_add_two_mul_packingRadius_sq_le_three
import Theorems.hex_03.hex_83.Thm_QEC_Locality_packingRadius_pos
import Theorems.hex_b9.hex_0a.Thm_QEC_Locality_packing_card_div_two_le_expanded_area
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
attribute [local simp] QEC.Coding.ChainComplexData.pureZLogicalQuotientEquivMiddleHomology_mk
attribute [local simp] QEC.Coding.FiniteSymplectic.form_apply
attribute [local simp] QEC.Coding.PauliSymplectic.binaryPauliKrausFamily_operator
attribute [local simp] QEC.Coding.StabilizerCode.BinaryStabilizerPresentation.interactionLength_sym2_mk
attribute [local simp] QEC.Coding.StabilizerCode.BinaryStabilizerPresentation.mem_interactionsAtLengthAtLeast_iff
attribute [local simp] QEC.Coding.StabilizerCode.BinaryStabilizerPresentation.sym2_diag_not_mem_fixedGeneratorInteractions
attribute [local simp] QEC.Coding.StabilizerCode.BinaryStabilizerPresentation.sym2_mk_mem_fixedGeneratorInteractions_iff_actual_support
attribute [local simp] QEC.Coding.StabilizerCode.BinaryStabilizerPresentation.sym2_mk_mem_interactionsAtLengthAtLeast_iff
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
open QEC QEC.Locality
open QEC Semantics Coding PauliSymplectic
open Coding.StabilizerCode
open Coding.StabilizerCode.BinaryStabilizerPresentation
universe u v
variable {ι : Type u} [Fintype ι] [DecidableEq ι]
variable {κ : Type v} [Fintype κ]
omit [Fintype ι]
namespace QEC.Locality
theorem _root_.solution
    (embedding : UnitSeparatedEmbedding2D ι) (region : Finset ι)
    (hRegion : region.Nonempty) (hTen : 10 ≤ region.card) :
    Real.sqrt ((region.card : ℝ) / 10) <
        (daiLiTenthCoreUpper embedding region hRegion).1 -
          (daiLiTenthCoreLower embedding region hRegion).1 ∨
      Real.sqrt ((region.card : ℝ) / 10) <
        (daiLiTenthCoreUpper embedding region hRegion).2 -
          (daiLiTenthCoreLower embedding region hRegion).2 := by
  classical
  let core := daiLiTenthCore embedding region hRegion
  let lower := daiLiTenthCoreLower embedding region hRegion
  let upper := daiLiTenthCoreUpper embedding region hRegion
  let width := upper.1 - lower.1
  let height := upper.2 - lower.2
  let radius := Real.sqrt ((region.card : ℝ) / 10)
  have hThreeNat := three_mul_region_card_lt_five_mul_daiLiTenthCore_card
    embedding region hRegion hTen
  have hThreeCoreNat : 3 * region.card < 5 * core.card := by
    simpa [core] using hThreeNat
  have hThree : 3 * (region.card : ℝ) < 5 * (core.card : ℝ) := by
    exact_mod_cast hThreeCoreNat
  have hCorePos : 0 < core.card := by
    omega
  obtain ⟨q, hqCore⟩ := Finset.card_pos.mp hCorePos
  have hqRectangle : embedding.point q ∈ rectangle lower upper := by
    simpa [core, lower, upper] using
      (mem_daiLiTenthCore_rectangle embedding region hRegion hqCore)
  rcases hqRectangle with ⟨⟨hqxLower, hqxUpper⟩, ⟨hqyLower, hqyUpper⟩⟩
  have hWidthNonneg : 0 ≤ width := by
    dsimp [width]
    linarith
  have hHeightNonneg : 0 ≤ height := by
    dsimp [height]
    linarith
  have hRadicand : 0 ≤ (region.card : ℝ) / 10 := by positivity
  have hRadiusNonneg : 0 ≤ radius := by
    dsimp [radius]
    exact Real.sqrt_nonneg _
  have hRadiusSq : radius ^ 2 = (region.card : ℝ) / 10 := by
    dsimp [radius]
    exact Real.sq_sqrt hRadicand
  have hRegionReal : (10 : ℝ) ≤ region.card := by exact_mod_cast hTen
  have hRadiusOne : 1 ≤ radius := by
    nlinarith
  by_contra hWide
  push Not at hWide
  obtain ⟨hWidth, hHeight⟩ := hWide
  have hPack := packing_card_div_two_le_expanded_area embedding core lower upper
    (by dsimp [lower, upper]; linarith)
    (by dsimp [lower, upper]; linarith)
    (by
      intro p hp
      simpa [core, lower, upper] using
        (mem_daiLiTenthCore_rectangle embedding region hRegion hp))
  have hWidthBound : width + 2 * packingRadius ≤ (1 + 2 * packingRadius) * radius := by
    calc
      width + 2 * packingRadius ≤ radius + 2 * packingRadius := by linarith
      _ ≤ (1 + 2 * packingRadius) * radius := by
        nlinarith [packingRadius_pos.le]
  have hHeightBound : height + 2 * packingRadius ≤ (1 + 2 * packingRadius) * radius := by
    calc
      height + 2 * packingRadius ≤ radius + 2 * packingRadius := by linarith
      _ ≤ (1 + 2 * packingRadius) * radius := by
        nlinarith [packingRadius_pos.le]
  have hExpanded : (width + 2 * packingRadius) * (height + 2 * packingRadius) ≤
      3 * radius ^ 2 := by
    calc
      _ ≤ ((1 + 2 * packingRadius) * radius) *
          ((1 + 2 * packingRadius) * radius) := by
        apply mul_le_mul hWidthBound hHeightBound
        · nlinarith [packingRadius_pos.le]
        · exact mul_nonneg (by nlinarith [packingRadius_pos.le]) hRadiusNonneg
      _ = (1 + 2 * packingRadius) ^ 2 * radius ^ 2 := by ring
      _ ≤ 3 * radius ^ 2 := by
        exact mul_le_mul_of_nonneg_right one_add_two_mul_packingRadius_sq_le_three
          (sq_nonneg radius)
  dsimp [width, height] at hPack hExpanded
  nlinarith
end QEC.Locality
