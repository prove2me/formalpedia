-- Prove2me | solution 1 for QEC.Locality.profileDivisionPotential_linearScale_le_one_of_threshold
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-05T17:29:39.584648+00:00
-- url     : https://prove2.me/submissions/ff6b7c83-9f7b-4cf2-adc6-dc398d4662e0

import Definitions.hex_85.hex_f4.Def_QEC_Locality_ConnectivityTradeoff_QuantitativeRecurrence
import Definitions.hex_94.hex_00.Def_QEC_Locality_SeparatorProfile_Quantitative
import Definitions.hex_b2.hex_95.Def_QEC_Locality_SeparatorProfile_DivisionPotential
import Theorems.hex_06.hex_7d.Thm_QEC_Locality_profileDivisionPotentialCoefficient_pos
import Theorems.hex_5a.hex_ba.Thm_QEC_Coding_ChainComplexData_pureZLogicalQuotientEquivMiddleHomology_mk
import Theorems.hex_1b.hex_82.Thm_QEC_Coding_FiniteSymplectic_form_apply
import Theorems.hex_1c.hex_8f.Thm_QEC_Coding_PauliSymplectic_binaryPauliKrausFamily_operator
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
namespace QEC.Locality
theorem _root_.solution
    {beta exponent : ℝ} (hbeta : 1 ≤ beta)
    (hexponent : 0 < exponent ∧ exponent < 1)
    {r : Nat} (hthreshold : profileDivisionThreshold beta exponent ≤ r) :
    profileDivisionPotentialCoefficient beta exponent *
        (r : ℝ) ^ (exponent - 1) /
          (1 / 4 : ℝ) ^ (1 - exponent) ≤ 1 := by
  let gap : ℝ := 1 - exponent
  let base : ℝ := profileDivisionPotentialCoefficient beta exponent /
    (1 / 4 : ℝ) ^ gap
  have hgap : 0 < gap := by dsimp [gap]; linarith
  have hquarterPow : 0 < (1 / 4 : ℝ) ^ gap := Real.rpow_pos_of_pos (by norm_num) gap
  have hbase : 0 < base := by
    exact div_pos (profileDivisionPotentialCoefficient_pos hbeta hexponent) hquarterPow
  have hbaseRoot : base ^ gap⁻¹ ≤ (r : ℝ) := by
    calc
      base ^ gap⁻¹ ≤
          (Nat.ceil
            ((profileDivisionPotentialCoefficient beta exponent /
              (1 / 4 : ℝ) ^ (1 - exponent)) ^ ((1 - exponent)⁻¹)) : Nat) := by
        exact_mod_cast (Nat.le_ceil (base ^ gap⁻¹))
      _ ≤ profileDivisionThreshold beta exponent := by
        exact_mod_cast (Nat.le_max_right
          (profileSeparatorThreshold beta exponent)
          (Nat.ceil
            ((profileDivisionPotentialCoefficient beta exponent /
              (1 / 4 : ℝ) ^ (1 - exponent)) ^ ((1 - exponent)⁻¹))))
      _ ≤ r := by exact_mod_cast hthreshold
  have hrPos : (0 : ℝ) < r := (Real.rpow_pos_of_pos hbase _).trans_le hbaseRoot
  have hgapPow : base ≤ (r : ℝ) ^ gap := by
    calc
      base = (base ^ gap⁻¹) ^ gap := by
        rw [← Real.rpow_mul hbase.le]
        field_simp [hgap.ne']
        simp
      _ ≤ (r : ℝ) ^ gap :=
        Real.rpow_le_rpow (Real.rpow_nonneg hbase.le _) hbaseRoot hgap.le
  have hdivide : base / (r : ℝ) ^ gap ≤ 1 :=
    (div_le_one (Real.rpow_pos_of_pos hrPos gap)).2 hgapPow
  have hrpowNeg : (r : ℝ) ^ (exponent - 1) = 1 / (r : ℝ) ^ gap := by
    rw [show exponent - 1 = -gap by dsimp [gap]; ring, Real.rpow_neg hrPos.le]
    simp [one_div]
  rw [hrpowNeg]
  change profileDivisionPotentialCoefficient beta exponent *
      (1 / (r : ℝ) ^ gap) / (1 / 4 : ℝ) ^ gap ≤ 1
  dsimp [base] at hdivide
  calc
    profileDivisionPotentialCoefficient beta exponent *
          (1 / (r : ℝ) ^ gap) / (1 / 4 : ℝ) ^ gap =
        (profileDivisionPotentialCoefficient beta exponent /
          (1 / 4 : ℝ) ^ gap) / (r : ℝ) ^ gap := by ring
    _ ≤ 1 := hdivide
end QEC.Locality
