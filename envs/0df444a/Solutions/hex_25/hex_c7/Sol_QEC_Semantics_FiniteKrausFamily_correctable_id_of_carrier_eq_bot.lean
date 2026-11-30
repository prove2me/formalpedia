-- Prove2me | solution 1 for QEC.Semantics.FiniteKrausFamily.correctable_id_of_carrier_eq_bot
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-05T11:34:01.016605+00:00
-- url     : https://prove2.me/submissions/6b9cf691-4027-4e09-b54a-596689ef7068

import Definitions.hex_f9.hex_e0.Def_QEC_Semantics_Channels_KrausKnillLaflamme
import Definitions.hex_40.hex_45.Def_QEC_Semantics_Channels_ChoiKraus
import Definitions.hex_8d.hex_6e.Def_QEC_Semantics_ErrorCorrection_KLRecovery
import Theorems.hex_15.hex_1b.Thm_QEC_Semantics_DensityOperator_pureOfNonzero_apply
import Theorems.hex_66.hex_69.Thm_QEC_Semantics_DensityOperator_pureOfNonzero_toOperator
import Theorems.hex_7c.hex_8d.Thm_QEC_Semantics_OperatorMatrix_matrixUnit_apply
import Theorems.hex_9b.hex_1a.Thm_QEC_Semantics_QuantumChannel_comp_apply
import Theorems.hex_e5.hex_80.Thm_QEC_Semantics_QuantumChannel_id_apply
import Theorems.hex_4d.hex_5b.Thm_QEC_Semantics_UnitaryTransport_conjDensity_apply
import Theorems.hex_8a.hex_12.Thm_QEC_Semantics_UnitaryTransport_conjDensity_toOperator
import Theorems.hex_ff.hex_7b.Thm_QEC_Semantics_partialTraceRightRaw_cptp_toLinearMap
import Theorems.hex_b7.hex_da.Thm_QEC_Semantics_partialTraceRightRaw_mapDensity_toOperator
attribute [local simp] QEC.Semantics.DensityOperator.pureOfNonzero_apply
attribute [local simp] QEC.Semantics.DensityOperator.pureOfNonzero_toOperator
attribute [local simp] QEC.Semantics.OperatorMatrix.matrixUnit_apply
attribute [local simp] QEC.Semantics.QuantumChannel.comp_apply
attribute [local simp] QEC.Semantics.QuantumChannel.id_apply
attribute [local simp] QEC.Semantics.UnitaryTransport.conjDensity_apply
attribute [local simp] QEC.Semantics.UnitaryTransport.conjDensity_toOperator
attribute [local simp] QEC.Semantics.partialTraceRightRaw_cptp_toLinearMap
attribute [local simp] QEC.Semantics.partialTraceRightRaw_mapDensity_toOperator



set_option autoImplicit false
universe u v w
open QEC
open QEC.Semantics
open scoped BigOperators ComplexOrder
noncomputable section
open QEC.Semantics.FiniteKrausFamily
variable {ι : Type v} [Fintype ι]
variable {κ : Type w} [Fintype κ]
variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace Complex H]
    [FiniteQuantumSystem H]
namespace QEC.Semantics.FiniteKrausFamily
theorem _root_.solution
    (E : FiniteKrausFamily ι H H) (C : QuantumCode H)
    (hE : E.Complete) (hC : C.carrier = ⊥) :
    Correctable H H C (E.toQuantumChannel hE) (QuantumChannel.id H) := by
  intro rho hρ
  have hrho_zero : rho.toOperator = 0 := by
    ext v
    have hv : rho.toOperator v ∈ (⊥ : Submodule Complex H) := by
      simpa [hC] using hρ v
    simpa using hv
  have htrace_zero : LinearMap.trace Complex H rho.toOperator = 0 := by
    rw [hrho_zero]
    simp
  have hcontr : (1 : Complex) = 0 := by
    rw [rho.trace_one] at htrace_zero
    exact htrace_zero
  exact False.elim ((one_ne_zero : (1 : Complex) ≠ 0) hcontr)
end QEC.Semantics.FiniteKrausFamily
