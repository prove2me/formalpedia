-- Prove2me | solution 1 for QEC.Semantics.validEffect_half_rankOne_of_inner_eq_two
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-05T11:52:18.917783+00:00
-- url     : https://prove2.me/submissions/fe48473d-def8-4bcb-9794-e0dbfc636bc1

import Definitions.hex_13.hex_64.Def_QEC_Semantics_ErrorCorrection_QuditReplacement
import Definitions.hex_8d.hex_6e.Def_QEC_Semantics_ErrorCorrection_KLRecovery
import Definitions.hex_f9.hex_60.Def_QEC_Semantics_ErrorCorrection_CodeSupport
import Definitions.hex_0c.hex_6e.Def_QEC_Semantics_ErrorCorrection_Detectability
import Definitions.hex_8f.hex_5b.Def_QEC_Semantics_ErrorCorrection_QuditNoInformation
import Theorems.hex_15.hex_1b.Thm_QEC_Semantics_DensityOperator_pureOfNonzero_apply
import Theorems.hex_66.hex_69.Thm_QEC_Semantics_DensityOperator_pureOfNonzero_toOperator
import Theorems.hex_7c.hex_8d.Thm_QEC_Semantics_OperatorMatrix_matrixUnit_apply
import Theorems.hex_9b.hex_1a.Thm_QEC_Semantics_QuantumChannel_comp_apply
import Theorems.hex_e5.hex_80.Thm_QEC_Semantics_QuantumChannel_id_apply
import Theorems.hex_a9.hex_33.Thm_QEC_Semantics_QuditSubsystem_additionalRetainedFactorSwap_apply_tmul
import Theorems.hex_4d.hex_5b.Thm_QEC_Semantics_UnitaryTransport_conjDensity_apply
import Theorems.hex_8a.hex_12.Thm_QEC_Semantics_UnitaryTransport_conjDensity_toOperator
import Theorems.hex_ff.hex_7b.Thm_QEC_Semantics_partialTraceRightRaw_cptp_toLinearMap
import Theorems.hex_b7.hex_da.Thm_QEC_Semantics_partialTraceRightRaw_mapDensity_toOperator
attribute [local simp] QEC.Semantics.DensityOperator.pureOfNonzero_apply
attribute [local simp] QEC.Semantics.DensityOperator.pureOfNonzero_toOperator
attribute [local simp] QEC.Semantics.OperatorMatrix.matrixUnit_apply
attribute [local simp] QEC.Semantics.QuantumChannel.comp_apply
attribute [local simp] QEC.Semantics.QuantumChannel.id_apply
attribute [local simp] QEC.Semantics.QuditSubsystem.additionalRetainedFactorSwap_apply_tmul
attribute [local simp] QEC.Semantics.UnitaryTransport.conjDensity_apply
attribute [local simp] QEC.Semantics.UnitaryTransport.conjDensity_toOperator
attribute [local simp] QEC.Semantics.partialTraceRightRaw_cptp_toLinearMap
attribute [local simp] QEC.Semantics.partialTraceRightRaw_mapDensity_toOperator



set_option autoImplicit false
noncomputable section
open QEC
open QEC.Semantics
open Classical
open scoped BigOperators ComplexOrder TensorProduct
universe u v
set_option maxHeartbeats 800000
namespace QEC.Semantics
theorem _root_.solution {H : Type u}
    [NormedAddCommGroup H] [InnerProductSpace Complex H] [FiniteQuantumSystem H]
    {x : H} (hxx : inner Complex x x = 2) :
    ValidEffect ((2 : Complex)⁻¹ •
      (InnerProductSpace.rankOne Complex x x).toLinearMap) := by
  have hxnorm : (‖x‖ ^ 2 : Complex) = 2 := by
    calc
      (‖x‖ ^ 2 : Complex) = inner Complex x x := (inner_self_eq_norm_sq_to_K x).symm
      _ = 2 := hxx
  let P : Operator H := (2 : Complex)⁻¹ •
    (InnerProductSpace.rankOne Complex x x).toLinearMap
  have hP : P.IsSymmetricProjection := by
    constructor
    · ext x
      simp [P, InnerProductSpace.rankOne_apply]
      rw [hxnorm]
      module
    · have hreal : starRingEnd Complex ((2 : Complex)⁻¹) = (2 : Complex)⁻¹ := by
        rw [map_inv₀]
        have htwo : starRingEnd Complex (2 : Complex) = 2 :=
          map_natCast (starRingEnd Complex) 2
        rw [htwo]
      simpa [P] using
        (InnerProductSpace.isSymmetric_rankOne_self (𝕜 := Complex) x).smul hreal
  have hOne : (1 : Operator H).IsSymmetricProjection := by
    constructor
    · exact one_mul _
    · intro y z
      simp
  refine ⟨hP.isPositive, ?_⟩
  exact (hP.sub_of_range_le_range hOne (by
    intro y _
    exact ⟨y, by simp⟩)).isPositive
end QEC.Semantics
