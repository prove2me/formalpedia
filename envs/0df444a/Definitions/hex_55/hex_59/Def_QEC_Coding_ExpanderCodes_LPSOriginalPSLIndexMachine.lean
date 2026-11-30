-- Prove2me | Definitions.hex_55.hex_59.Def_QEC_Coding_ExpanderCodes_LPSOriginalPSLIndexMachine
-- name    : QEC_Coding_ExpanderCodes_LPSOriginalPSLIndexMachine
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-07T10:39:18.890632+00:00
-- url     : https://prove2.me/theorems/5559e712-8c00-43c7-9809-45f16a54ce4a
-- title:
--   LPSOriginal PSLIndex Machine
-- statement:
--   Definitions and structural lemmas for LPSOriginal PSLIndex Machine, from The Lean-QECert contributors's pinned Lean-QECert development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/ExpanderCodes/LPSOriginalPSLIndexMachine.lean

import Definitions.hex_57.hex_9a.Def_QEC_Coding_BitTuring_CountedFlagLoop
import Definitions.hex_7e.hex_71.Def_QEC_Coding_ExpanderCodes_LPSOriginalPSLListMachine
import Theorems.hex_a2.hex_6f.Thm_QEC_Coding_BitTuring_CountedFlagLoop_halt_eq
import Theorems.hex_35.hex_1d.Thm_QEC_Coding_BitTuring_CountedFlagLoop_start_zero
import Theorems.hex_c3.hex_f8.Thm_QEC_Coding_BitTuring_UnaryArithmetic_FactorTest_halt_eq
import Theorems.hex_0a.hex_f4.Thm_QEC_Coding_BitTuring_UnaryArithmetic_FieldProjection_raw_append_last
import Theorems.hex_3e.hex_be.Thm_QEC_Coding_BitTuring_UnaryArithmetic_FieldProjection_stream_length
import Theorems.hex_cf.hex_96.Thm_QEC_Coding_BitTuring_UnaryArithmetic_unary_length
import Theorems.hex_5a.hex_ba.Thm_QEC_Coding_ChainComplexData_pureZLogicalQuotientEquivMiddleHomology_mk
import Theorems.hex_82.hex_3d.Thm_QEC_Coding_LiftedProduct_firstRestriction_firstZeroExtension
import Theorems.hex_16.hex_2b.Thm_QEC_Coding_LiftedProduct_firstRestriction_secondZeroExtension
import Theorems.hex_7a.hex_aa.Thm_QEC_Coding_LiftedProduct_secondRestriction_firstZeroExtension
import Theorems.hex_08.hex_e4.Thm_QEC_Coding_LiftedProduct_secondRestriction_secondZeroExtension
import Theorems.hex_a0.hex_17.Thm_QEC_Coding_ProductExpansion_HammingWeight_neg
import Theorems.hex_55.hex_8e.Thm_QEC_Coding_ProductExpansion_column_transpose
import Theorems.hex_c4.hex_9e.Thm_QEC_Coding_ProductExpansion_row_transpose
import Theorems.hex_8c.hex_55.Thm_QEC_Coding_TannerLiftedProduct_JacobiCubeProduct_signedEuler_jtpPositiveTerm
import Theorems.hex_95.hex_37.Thm_QEC_Coding_TannerLiftedProduct_JacobiGeneralCore_FormalPowerSeries_qPochhammer_zero
import Theorems.hex_de.hex_0a.Thm_QEC_Coding_TannerLiftedProduct_JacobiGeneralCore_qBinom_succ_zero
import Theorems.hex_a5.hex_22.Thm_QEC_Coding_TannerLiftedProduct_JacobiGeneralCore_qBinom_zero_right
import Theorems.hex_ba.hex_91.Thm_QEC_Coding_TannerLiftedProduct_JacobiGeneralCore_qBinom_zero_succ
import Theorems.hex_8f.hex_09.Thm_QEC_Coding_TannerLiftedProduct_JacobiGeneralCore_qBinom_zero_zero
import Theorems.hex_3c.hex_10.Thm_QEC_Coding_TannerLiftedProduct_JacobiGeneralCore_qPochhammer_zero
import Theorems.hex_c5.hex_c4.Thm_QEC_Coding_TannerLiftedProduct_LPSPSLSearchMachine_mapped_original_representatives
import Theorems.hex_9c.hex_30.Thm_QEC_Coding_TannerLiftedProduct_LPSResiduePrime_q_le_two_mul_card_psl
import Theorems.hex_7e.hex_f7.Thm_QEC_Coding_TannerLiftedProduct_coeff_jacobiFourSquareSeries_zero
import Theorems.hex_c6.hex_98.Thm_QEC_Coding_TannerLiftedProduct_coeff_jacobiGeometricSeries
import Theorems.hex_91.hex_c6.Thm_QEC_Coding_TannerLiftedProduct_coeff_jacobiLambertTerm
import Theorems.hex_ae.hex_31.Thm_QEC_Coding_TannerLiftedProduct_coeff_jacobiSignedCubeSeries
import Theorems.hex_cd.hex_25.Thm_QEC_Coding_TannerLiftedProduct_coeff_jacobiSignedCubeSeriesRaw
import Theorems.hex_d9.hex_d9.Thm_QEC_Coding_TannerLiftedProduct_coeff_jacobiWeightedSquareSeries
import Theorems.hex_b1.hex_60.Thm_QEC_Coding_TannerLiftedProduct_coeff_jacobiWeightedTriangularSeries
import Theorems.hex_36.hex_e0.Thm_QEC_Coding_TannerLiftedProduct_coeff_rationalBilateralTriangularSeries
import Theorems.hex_d2.hex_d4.Thm_QEC_Coding_TannerLiftedProduct_coeff_rationalIntegerThetaSeries
import Theorems.hex_85.hex_98.Thm_QEC_Coding_TannerLiftedProduct_coeff_rationalTriangularThetaSeries
import Theorems.hex_4f.hex_1b.Thm_QEC_Coding_TannerLiftedProduct_constantCoeff_jacobiEulerSixProduct
import Theorems.hex_99.hex_b3.Thm_QEC_Coding_TannerLiftedProduct_constantCoeff_jacobiEulerSquareProduct
import Theorems.hex_6e.hex_62.Thm_QEC_Coding_TannerLiftedProduct_constantCoeff_jacobiThetaProduct
import Theorems.hex_b2.hex_c0.Thm_QEC_Coding_TannerLiftedProduct_constantCoeff_jacobiTriangularProduct
import Theorems.hex_b4.hex_67.Thm_QEC_Coding_TannerLiftedProduct_constantCoeff_rationalBilateralTriangularSeries
import Theorems.hex_55.hex_30.Thm_QEC_Coding_TannerLiftedProduct_constantCoeff_rationalIntegerThetaSeries
import Theorems.hex_41.hex_45.Thm_QEC_Coding_TannerLiftedProduct_constantCoeff_rationalTriangularThetaSeries
import Theorems.hex_86.hex_a5.Thm_QEC_Coding_TannerLiftedProduct_horizontalNeighbor_horizontalNeighbor
import Theorems.hex_ba.hex_2a.Thm_QEC_Coding_TannerLiftedProduct_integerTriangularRoots_zero
import Theorems.hex_e1.hex_36.Thm_QEC_Coding_TannerLiftedProduct_jacobiLaurentEvalOne_T
import Theorems.hex_c3.hex_a1.Thm_QEC_Coding_TannerLiftedProduct_jacobiParityReindex_inl
import Theorems.hex_6f.hex_32.Thm_QEC_Coding_TannerLiftedProduct_jacobiParityReindex_inr
import Theorems.hex_84.hex_c0.Thm_QEC_Coding_TannerLiftedProduct_jacobiPowerSeriesEvalOne_C_T
import Theorems.hex_42.hex_38.Thm_QEC_Coding_TannerLiftedProduct_jacobiPowerSeriesEvalOne_X
import Theorems.hex_13.hex_3d.Thm_QEC_Coding_TannerLiftedProduct_lpsEffectiveResiduePrimeAt_q
import Theorems.hex_b2.hex_f1.Thm_QEC_Coding_TannerLiftedProduct_lpsQuaternionLabel_conj
import Theorems.hex_b9.hex_d8.Thm_QEC_Coding_TannerLiftedProduct_lpsResiduePrimeAt_q
import Theorems.hex_89.hex_df.Thm_QEC_Coding_TannerLiftedProduct_rightDoubleCoverNeighbor_rightDoubleCoverNeighbor
import Theorems.hex_8b.hex_34.Thm_QEC_Coding_TannerLiftedProduct_sideInverseEquiv_apply
import Theorems.hex_cf.hex_53.Thm_QEC_Coding_TannerLiftedProduct_sideInverseEquiv_symm_apply
import Theorems.hex_81.hex_5a.Thm_QEC_QLDPC_CheckIncidence_mem_checkSupport
import Theorems.hex_70.hex_b2.Thm_QEC_QLDPC_CheckIncidence_mem_variableSupport
import Theorems.hex_18.hex_99.Thm_QEC_QLDPC_FiniteQuditCheckPresentation_blockLength_eq_card
import Theorems.hex_3a.hex_bf.Thm_QEC_QLDPC_FiniteQuditCheckPresentation_incidence_iff_mem_region
import Theorems.hex_2c.hex_3c.Thm_QEC_QLDPC_FiniteQuditCheckPresentation_mem_variableSupport_iff_mem_region
import Theorems.hex_44.hex_f4.Thm_QEC_QLDPC_FiniteQuditCheck_globalOperator_eq_extendLocalToRegister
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
import Theorems.hex_a9.hex_33.Thm_QEC_Semantics_QuditSubsystem_additionalRetainedFactorSwap_apply_tmul
import Theorems.hex_58.hex_f5.Thm_QEC_Semantics_QuditSubsystem_replacementFactorizedKraus_operator
import Theorems.hex_4d.hex_5b.Thm_QEC_Semantics_UnitaryTransport_conjDensity_apply
import Theorems.hex_8a.hex_12.Thm_QEC_Semantics_UnitaryTransport_conjDensity_toOperator
import Theorems.hex_ff.hex_7b.Thm_QEC_Semantics_partialTraceRightRaw_cptp_toLinearMap
import Theorems.hex_b7.hex_da.Thm_QEC_Semantics_partialTraceRightRaw_mapDensity_toOperator
attribute [local simp] QEC.Coding.ChainComplexData.pureZLogicalQuotientEquivMiddleHomology_mk
attribute [local simp] QEC.Coding.LiftedProduct.firstRestriction_firstZeroExtension
attribute [local simp] QEC.Coding.LiftedProduct.firstRestriction_secondZeroExtension
attribute [local simp] QEC.Coding.LiftedProduct.secondRestriction_firstZeroExtension
attribute [local simp] QEC.Coding.LiftedProduct.secondRestriction_secondZeroExtension
attribute [local simp] QEC.Coding.ProductExpansion.HammingWeight_neg
attribute [local simp] QEC.Coding.ProductExpansion.column_transpose
attribute [local simp] QEC.Coding.ProductExpansion.row_transpose
attribute [local simp] QEC.Coding.TannerLiftedProduct.JacobiCubeProduct.signedEuler_jtpPositiveTerm
attribute [local simp] QEC.Coding.TannerLiftedProduct.JacobiGeneralCore.FormalPowerSeries.qPochhammer_zero
attribute [local simp] QEC.Coding.TannerLiftedProduct.JacobiGeneralCore.qBinom_succ_zero
attribute [local simp] QEC.Coding.TannerLiftedProduct.JacobiGeneralCore.qBinom_zero_right
attribute [local simp] QEC.Coding.TannerLiftedProduct.JacobiGeneralCore.qBinom_zero_succ
attribute [local simp] QEC.Coding.TannerLiftedProduct.JacobiGeneralCore.qBinom_zero_zero
attribute [local simp] QEC.Coding.TannerLiftedProduct.JacobiGeneralCore.qPochhammer_zero
attribute [local simp] QEC.Coding.TannerLiftedProduct.coeff_jacobiFourSquareSeries_zero
attribute [local simp] QEC.Coding.TannerLiftedProduct.coeff_jacobiGeometricSeries
attribute [local simp] QEC.Coding.TannerLiftedProduct.coeff_jacobiLambertTerm
attribute [local simp] QEC.Coding.TannerLiftedProduct.coeff_jacobiSignedCubeSeries
attribute [local simp] QEC.Coding.TannerLiftedProduct.coeff_jacobiSignedCubeSeriesRaw
attribute [local simp] QEC.Coding.TannerLiftedProduct.coeff_jacobiWeightedSquareSeries
attribute [local simp] QEC.Coding.TannerLiftedProduct.coeff_jacobiWeightedTriangularSeries
attribute [local simp] QEC.Coding.TannerLiftedProduct.coeff_rationalBilateralTriangularSeries
attribute [local simp] QEC.Coding.TannerLiftedProduct.coeff_rationalIntegerThetaSeries
attribute [local simp] QEC.Coding.TannerLiftedProduct.coeff_rationalTriangularThetaSeries
attribute [local simp] QEC.Coding.TannerLiftedProduct.constantCoeff_jacobiEulerSixProduct
attribute [local simp] QEC.Coding.TannerLiftedProduct.constantCoeff_jacobiEulerSquareProduct
attribute [local simp] QEC.Coding.TannerLiftedProduct.constantCoeff_jacobiThetaProduct
attribute [local simp] QEC.Coding.TannerLiftedProduct.constantCoeff_jacobiTriangularProduct
attribute [local simp] QEC.Coding.TannerLiftedProduct.constantCoeff_rationalBilateralTriangularSeries
attribute [local simp] QEC.Coding.TannerLiftedProduct.constantCoeff_rationalIntegerThetaSeries
attribute [local simp] QEC.Coding.TannerLiftedProduct.constantCoeff_rationalTriangularThetaSeries
attribute [local simp] QEC.Coding.TannerLiftedProduct.horizontalNeighbor_horizontalNeighbor
attribute [local simp] QEC.Coding.TannerLiftedProduct.integerTriangularRoots_zero
attribute [local simp] QEC.Coding.TannerLiftedProduct.jacobiLaurentEvalOne_T
attribute [local simp] QEC.Coding.TannerLiftedProduct.jacobiParityReindex_inl
attribute [local simp] QEC.Coding.TannerLiftedProduct.jacobiParityReindex_inr
attribute [local simp] QEC.Coding.TannerLiftedProduct.jacobiPowerSeriesEvalOne_C_T
attribute [local simp] QEC.Coding.TannerLiftedProduct.jacobiPowerSeriesEvalOne_X
attribute [local simp] QEC.Coding.TannerLiftedProduct.lpsEffectiveResiduePrimeAt_q
attribute [local simp] QEC.Coding.TannerLiftedProduct.lpsQuaternionLabel_conj
attribute [local simp] QEC.Coding.TannerLiftedProduct.lpsResiduePrimeAt_q
attribute [local simp] QEC.Coding.TannerLiftedProduct.rightDoubleCoverNeighbor_rightDoubleCoverNeighbor
attribute [local simp] QEC.Coding.TannerLiftedProduct.sideInverseEquiv_apply
attribute [local simp] QEC.Coding.TannerLiftedProduct.sideInverseEquiv_symm_apply
attribute [local simp] QEC.QLDPC.CheckIncidence.mem_checkSupport
attribute [local simp] QEC.QLDPC.CheckIncidence.mem_variableSupport
attribute [local simp] QEC.QLDPC.FiniteQuditCheck.globalOperator_eq_extendLocalToRegister
attribute [local simp] QEC.QLDPC.FiniteQuditCheckPresentation.blockLength_eq_card
attribute [local simp] QEC.QLDPC.FiniteQuditCheckPresentation.incidence_iff_mem_region
attribute [local simp] QEC.QLDPC.FiniteQuditCheckPresentation.mem_variableSupport_iff_mem_region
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
attribute [local simp] QEC.Semantics.QuditSubsystem.additionalRetainedFactorSwap_apply_tmul
attribute [local simp] QEC.Semantics.QuditSubsystem.replacementFactorizedKraus_operator
attribute [local simp] QEC.Semantics.UnitaryTransport.conjDensity_apply
attribute [local simp] QEC.Semantics.UnitaryTransport.conjDensity_toOperator
attribute [local simp] QEC.Semantics.partialTraceRightRaw_cptp_toLinearMap
attribute [local simp] QEC.Semantics.partialTraceRightRaw_mapDensity_toOperator


set_option autoImplicit false
namespace QEC.Coding.TannerLiftedProduct.LPSOriginalPSLIndexMachine
open QEC.Coding.BitTuring QEC.Coding.BitTuring.UnaryArithmetic Turing StateTransition
open QEC.Coding.TannerLiftedProduct.LPSPSLSearchMachine
open scoped MatrixGroups
local instance _p2m_local_instance_70373be6ef_21:Fact (Even (Fintype.card (Fin 2))):=⟨by simp⟩
def rowIndex (q:ℕ) [Fact q.Prime] (A:SL(2,ZMod q)):List SL(2,ZMod q)→ℕ
 | []=>0
 | B::R=>if matchFlag q A B then 0 else rowIndex q A R+1
def indexedMachine:=CountedFlagLoop.machine bodyMachine
noncomputable def callBudget (L H:ℕ):ℕ:=bodyTime.eval L+3*L+H+6
noncomputable def indexedExecAux (q L H:ℕ) [Fact q.Prime] (A:SL(2,ZMod q)) (R:List SL(2,ZMod q)) (n:ℕ)
 (hsize:(input q A R).length≤ L) (hcount:n+R.length≤ H) (hpos:1≤ L):
 EvalsToInTime (TM2.step (CountedFlagLoop.program bodyMachine))
  (CountedFlagLoop.start bodyMachine (input q A R) (unary n))
  (some (CountedFlagLoop.halt bodyMachine (unary (n+rowIndex q A R))))
  ((R.length+1)*callBudget L H):=by
 induction R generalizing n with
 | nil=>
  have hb:=bodyEmptyExec q A
  have h:=CountedFlagLoop.terminalExec bodyMachine (by simp [bodyMachine,Composition.machine])
   (input q A []) [false] (unary n) _ hb
  have hm:=Composition.polynomial_eval_monotone bodyTime hsize
  dsimp only at hm
  have hh:EvalsToInTime (TM2.step (CountedFlagLoop.program bodyMachine))
    (CountedFlagLoop.start bodyMachine (input q A []) (unary n))
    (some (CountedFlagLoop.halt bodyMachine (unary n).reverse)) (callBudget L H):=by
   refine {h with steps_le_m:=h.steps_le_m.trans ?_}
   simp only [List.length_cons,List.length_nil,unary_length,callBudget]
   simp only [List.length_nil,Nat.add_zero] at hcount
   omega
  simpa only [rowIndex,Nat.add_zero,List.length_nil,Nat.zero_add,Nat.one_mul,unary,List.reverse_replicate] using hh
 | cons B R ih=>
  have hb:=bodyConsExec q A B R
  have hm:=Composition.polynomial_eval_monotone bodyTime hsize
  dsimp only at hm
  cases hf:matchFlag q A B with
  | true=>
   rw [hf] at hb
   have h:=CountedFlagLoop.terminalExec bodyMachine (by simp [bodyMachine,Composition.machine])
    (input q A (B::R)) [true] (unary n) _ hb
   have hh:EvalsToInTime (TM2.step (CountedFlagLoop.program bodyMachine))
    (CountedFlagLoop.start bodyMachine (input q A (B::R)) (unary n))
    (some (CountedFlagLoop.halt bodyMachine (unary n).reverse)) (((B::R).length+1)*callBudget L H):=by
    refine {h with steps_le_m:=h.steps_le_m.trans ?_}
    have hc:bodyTime.eval (input q A (B::R)).length+3*[true].length+(unary n).length+6≤ callBudget L H:=by
     simp only [List.length_cons,List.length_nil,unary_length,callBudget]
     simp only [List.length_cons] at hcount
     omega
    have hp:callBudget L H≤((B::R).length+1)*callBudget L H:=by simp only [List.length_cons];nlinarith
    exact hc.trans hp
   simpa only [rowIndex,hf,↓reduceIte,Nat.add_zero,unary,List.reverse_replicate] using hh
  | false=>
   rw [hf] at hb
   have h:=CountedFlagLoop.continueExec bodyMachine (by simp [bodyMachine,Composition.machine])
    (input q A (B::R)) (input q A R) (unary n) _ hb
   have hs:(input q A R).length≤ L:=(input_tail_le q A B R).trans hsize
   have hn:n+1+R.length≤ H:=by simp only [List.length_cons] at hcount;omega
   have ht:=ih (n+1) hs hn
   have he:true::unary n=unary (n+1):=by simp [unary,List.replicate_succ]
   rw [he] at h
   have hh:EvalsToInTime (TM2.step (CountedFlagLoop.program bodyMachine))
    (CountedFlagLoop.start bodyMachine (input q A (B::R)) (unary n))
    (some (CountedFlagLoop.start bodyMachine (input q A R) (unary (n+1)))) (callBudget L H):=by
    refine {h with steps_le_m:=h.steps_le_m.trans ?_}
    have hl:((input q A R).length)≤ L:=hs
    dsimp only [callBudget]
    omega
   have hc:=EvalsToInTime.trans (TM2.step (CountedFlagLoop.program bodyMachine))
    (callBudget L H) ((R.length+1)*callBudget L H)
    (CountedFlagLoop.start bodyMachine (input q A (B::R)) (unary n))
    (CountedFlagLoop.start bodyMachine (input q A R) (unary (n+1)))
    (some (CountedFlagLoop.halt bodyMachine (unary (n+1+rowIndex q A R)))) hh ht
   have heq:(R.length+1)*callBudget L H+callBudget L H=((B::R).length+1)*callBudget L H:=by simp only [List.length_cons];ring
   rw [heq] at hc
   simpa only [rowIndex,hf,Bool.false_eq_true,↓reduceIte,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using hc
end QEC.Coding.TannerLiftedProduct.LPSOriginalPSLIndexMachine
namespace QEC.Coding.TannerLiftedProduct.LPSOriginalPSLIndexMachine
open QEC.Coding.BitTuring QEC.Coding.BitTuring.UnaryArithmetic Turing StateTransition
open QEC.Coding.TannerLiftedProduct.LPSPSLSearchMachine
open scoped MatrixGroups
local instance _p2m_local_instance_70373be6ef_108:Fact (Even (Fintype.card (Fin 2))):=⟨by simp⟩
theorem rowIndex_idxOf (q:ℕ) [Fact q.Prime] (A:SL(2,ZMod q)) (R:List SL(2,ZMod q)):
 let :=lpsPSLDecidableEq q
 rowIndex q A R=(R.map (quotient q)).idxOf (quotient q A):=by
 let :=lpsPSLDecidableEq q
 induction R with
 | nil=>rfl
 | cons B R ih=>
  by_cases h:quotient q B=quotient q A
  · simp only [quotient] at h
    simp [rowIndex,matchFlag,quotient,h]
  · simp only [quotient] at h
    simp [rowIndex,matchFlag,quotient,h,ih]
theorem original_source_index (q:ℕ) [Fact q.Prime] (A:SL(2,ZMod q)):
 rowIndex q A (representatives q (lpsSLList q))=((lpsPSLEnumerationEquiv q).symm (quotient q A)).val:=by
 let :=lpsPSLDecidableEq q
 have h:=rowIndex_idxOf q A (representatives q (lpsSLList q))
 rw [mapped_original_representatives] at h
 change rowIndex q A (representatives q (lpsSLList q))=(lpsPSLList q).idxOf (quotient q A)
 exact h
end QEC.Coding.TannerLiftedProduct.LPSOriginalPSLIndexMachine
namespace QEC.Coding.TannerLiftedProduct.LPSOriginalPSLIndexMachine
open QEC.Coding.BitTuring QEC.Coding.BitTuring.UnaryArithmetic Turing StateTransition
open QEC.Coding.TannerLiftedProduct.LPSPSLSearchMachine
open scoped MatrixGroups
local instance _p2m_local_instance_70373be6ef_143:Fact (Even (Fintype.card (Fin 2))):=⟨by simp⟩
noncomputable def indexedTime:Polynomial ℕ:=(Polynomial.X+1)*(bodyTime+Polynomial.C 4*Polynomial.X+Polynomial.C 6)
noncomputable def indexedExec (q:ℕ) [Fact q.Prime] (A:SL(2,ZMod q)) (R:List SL(2,ZMod q)):
 EvalsToInTime (TM2.step indexedMachine.program) (indexedMachine.init (input q A R))
  (some (indexedMachine.halt (unary (rowIndex q A R)))) (indexedTime.eval (input q A R).length):=by
 let L:=(input q A R).length
 have hc:R.length≤ L:=by
  have h:=rows_count_bound q R
  dsimp [L,input]
  simp only [List.length_append]
  omega
 have h:=indexedExecAux q L L A R 0 (by rfl) (by simpa only [Nat.zero_add] using hc) (input_pos q A R)
 have hb:EvalsToInTime (TM2.step (CountedFlagLoop.program bodyMachine))
  (CountedFlagLoop.start bodyMachine (input q A R) [])
  (some (CountedFlagLoop.halt bodyMachine (unary (rowIndex q A R))))
  (indexedTime.eval (input q A R).length):=by
  have he:callBudget L L=bodyTime.eval L+4*L+6:=by dsimp only [callBudget];omega
  have hm:=Nat.mul_le_mul_right (callBudget L L) (Nat.add_le_add_right hc 1)
  have hp:((R.length+1)*callBudget L L)≤ indexedTime.eval L:=by
   simpa only [indexedTime,Polynomial.eval_mul,Polynomial.eval_add,Polynomial.eval_C,
    Polynomial.eval_X,Polynomial.eval_one,he] using hm
  have hh: EvalsToInTime (TM2.step (CountedFlagLoop.program bodyMachine))
   (CountedFlagLoop.start bodyMachine (input q A R) (unary 0))
   (some (CountedFlagLoop.halt bodyMachine (unary (0+rowIndex q A R))))
   (indexedTime.eval L):={h with steps_le_m:=h.steps_le_m.trans hp}
  simpa only [unary,List.replicate_zero,Nat.zero_add] using hh
 rw [CountedFlagLoop.start_zero,CountedFlagLoop.halt_eq] at hb
 exact hb
noncomputable def indexedOutputsInTime (q:ℕ) [Fact q.Prime] (A:SL(2,ZMod q)) (R:List SL(2,ZMod q)):
 TM2OutputsInTime indexedMachine.toFinTM2 (input q A R) (some (unary (rowIndex q A R)))
  (indexedTime.eval (input q A R).length):=
 Machine.outputsInTime indexedMachine _ _ _ (indexedExec q A R)
end QEC.Coding.TannerLiftedProduct.LPSOriginalPSLIndexMachine
namespace QEC.Coding.TannerLiftedProduct.LPSOriginalPSLIndexMachine.Initializer
open QEC.Coding.BitTuring QEC.Coding.BitTuring.UnaryArithmetic Turing StateTransition FieldProjection
open QEC.Coding.TannerLiftedProduct
open QEC.Coding.TannerLiftedProduct.LPSPSLSearchMachine
open scoped MatrixGroups
local instance _p2m_local_instance_70373be6ef_184:Fact (Even (Fintype.card (Fin 2))):=⟨by simp⟩
abbrev Input:=Σa:LPSOriginalPSLListMachine.Initializer.Input,SL(2,ZMod a.val)
instance (a:Input):Fact a.1.val.Prime:=⟨a.1.property⟩
def input (a:Input):List Bool:=raw ((coords a.1.val a.2).reverse++[a.1.val])
theorem input_eq (a:Input):input a=stream (coords a.1.val a.2).reverse++unary a.1.val:=by
 exact raw_append_last _ _
theorem input_reverse (a:Input):(input a).reverse=raw (header a.1.val a.2):=by
 have h0:=raw_append_last [(a.2.val 1 1).val,(a.2.val 1 0).val,(a.2.val 0 1).val,(a.2.val 0 0).val] a.1.val
 have h1:=raw_append_last [a.1.val,(a.2.val 0 0).val,(a.2.val 0 1).val,(a.2.val 1 0).val] (a.2.val 1 1).val
 change (raw ([(a.2.val 1 1).val,(a.2.val 1 0).val,(a.2.val 0 1).val,(a.2.val 0 0).val]++[a.1.val])).reverse=
  raw ([a.1.val,(a.2.val 0 0).val,(a.2.val 0 1).val,(a.2.val 1 0).val]++[(a.2.val 1 1).val])
 rw [h0,h1]
 simp [stream,unary,List.reverse_append,List.reverse_cons,List.append_assoc]
def drop:=TailProjection.machine 3 (fun _=>false)
theorem selected_none (i:ℕ) (xs:List ℕ):fields 3 (fun _=>false) i xs=[]:=by
 induction xs generalizing i with
 | nil=>rfl
 | cons b xs ih=>simp [fields,maskAt,ih]
noncomputable def dropExec (a:Input):
 EvalsToInTime (TM2.step drop.program) (drop.init (input a)) (some (drop.halt (false::unary a.1.val)))
  (TailProjection.time.eval (input a).length):=by
 have h:=TailProjection.polyExec 3 (fun _=>false) (coords a.1.val a.2).reverse
  (by simp [coords,LPSMatrixProductMachine.fields]) (unary a.1.val)
 rw [selected_none] at h
 simp only [raw,stream,List.dropLast_nil,List.nil_append] at h
 rw [input_eq]
 exact h
def psl:=LPSOriginalPSLListMachine.machine
def pslSwitch:=BooleanSwitch.machine psl psl
noncomputable def pslSwitchTime:Polynomial ℕ:=LPSOriginalPSLListMachine.time+Polynomial.C 2
theorem psl_io:psl.input≠psl.output:=by simp [psl,LPSOriginalPSLListMachine.machine,Composition.machine]
noncomputable def pslSwitchExec (a:Input):
 EvalsToInTime (TM2.step pslSwitch.program) (pslSwitch.init (false::unary a.1.val))
  (some (pslSwitch.halt (LPSOriginalPSLListMachine.output a.1.val)))
  (pslSwitchTime.eval (false::unary a.1.val).length):=by
 have hp:=LPSOriginalPSLListMachine.exec a.1
 have h:=BooleanSwitch.execB psl psl psl_io psl_io _ _ _ hp
 refine {h with steps_le_m:=h.steps_le_m.trans ?_}
 have hm:=Composition.polynomial_eval_monotone LPSOriginalPSLListMachine.time
  (show (unary a.1.val).length≤(false::unary a.1.val).length by simp)
 dsimp only at hm
 simp only [pslSwitchTime,Polynomial.eval_add,Polynomial.eval_C]
 exact Nat.add_le_add_right hm 2
def rowsBody:=Composition.machine drop pslSwitch
noncomputable def rowsTime:Polynomial ℕ:=Composition.timePolynomial drop TailProjection.time pslSwitchTime
noncomputable def rowsExec (a:Input):
 EvalsToInTime (TM2.step rowsBody.program) (rowsBody.init (input a))
  (some (rowsBody.halt (LPSOriginalPSLListMachine.output a.1.val))) (rowsTime.eval (input a).length):=
 LPSOriginalPSLListMachine.Initializer.composeRuns drop pslSwitch _ _ _ TailProjection.time pslSwitchTime
  (dropExec a) (pslSwitchExec a)
theorem original_fields_nonempty (a:Input):
 (representatives a.1.val (lpsSLList a.1.val)).flatMap (coords a.1.val)≠[]:=by
 have hm:(1:PSL(2,ZMod a.1.val))∈(representatives a.1.val (lpsSLList a.1.val)).map (quotient a.1.val):=by
  rw [mapped_original_representatives]
  exact mem_lpsPSLList a.1.val 1
 obtain ⟨A,hA,_⟩:=List.mem_map.mp hm
 intro he
 have hh:∀B∈representatives a.1.val (lpsSLList a.1.val),coords a.1.val B=[]:=List.flatMap_eq_nil_iff.mp he
 have hz:=hh A hA
 simp [coords,LPSMatrixProductMachine.fields] at hz
theorem marked_source (a:Input):LPSOriginalPSLListMachine.output a.1.val++[false]=
 rows a.1.val (representatives a.1.val (lpsSLList a.1.val)):=by
 change raw ((representatives a.1.val (lpsSLList a.1.val)).flatMap (coords a.1.val))++[false]=_
 rw [MatrixListQuery.delimiter_raw _ (original_fields_nonempty a)]
 rfl
def reverseRows:=Composition.machine rowsBody LPSOriginalPSLListMachine.Initializer.markReverse
noncomputable def reverseRowsTime:Polynomial ℕ:=Composition.timePolynomial rowsBody rowsTime LPSOriginalPSLListMachine.Initializer.markReverseTime
noncomputable def reverseRowsExec (a:Input):
 EvalsToInTime (TM2.step reverseRows.program) (reverseRows.init (input a))
  (some (reverseRows.halt (rows a.1.val (representatives a.1.val (lpsSLList a.1.val))).reverse))
  (reverseRowsTime.eval (input a).length):=by
 have hm:=LPSOriginalPSLListMachine.Initializer.markReverseExec (LPSOriginalPSLListMachine.output a.1.val)
 rw [marked_source] at hm
 exact LPSOriginalPSLListMachine.Initializer.composeRuns rowsBody LPSOriginalPSLListMachine.Initializer.markReverse _ _ _
  rowsTime LPSOriginalPSLListMachine.Initializer.markReverseTime (rowsExec a) hm
def switch:=BooleanSwitch.machine reverseRows reverseRows
noncomputable def switchTime:Polynomial ℕ:=reverseRowsTime+Polynomial.C 2
noncomputable def switchExec (a:Input):
 EvalsToInTime (TM2.step switch.program) (switch.init (false::input a))
  (some (switch.halt (rows a.1.val (representatives a.1.val (lpsSLList a.1.val))).reverse))
  (switchTime.eval (false::input a).length):=by
 have h:=BooleanSwitch.execB reverseRows reverseRows (by simp [reverseRows,Composition.machine])
  (by simp [reverseRows,Composition.machine]) _ _ _ (reverseRowsExec a)
 refine {h with steps_le_m:=h.steps_le_m.trans ?_}
 have hm:=Composition.polynomial_eval_monotone reverseRowsTime
  (show (input a).length≤(false::input a).length by simp)
 dsimp only at hm
 simp only [switchTime,Polynomial.eval_add,Polynomial.eval_C]
 exact Nat.add_le_add_right hm 2
def retain:=RetainedInput.machine switch
noncomputable def retainTime:Polynomial ℕ:=RetainedInput.timePolynomial switch switchTime
noncomputable def retainExec (a:Input):
 EvalsToInTime (TM2.step retain.program) (retain.init (false::input a))
  (some (retain.halt ((rows a.1.val (representatives a.1.val (lpsSLList a.1.val))).reverse++false::input a)))
  (retainTime.eval (false::input a).length):=
 RetainedInput.executes_polynomial switch (fun a:Input=>false::input a)
  (fun a=>(rows a.1.val (representatives a.1.val (lpsSLList a.1.val))).reverse) switchTime switchExec a
def restore:=Composition.machine retain BitReverse.machine
noncomputable def restoreTime:Polynomial ℕ:=Composition.timePolynomial retain retainTime (Polynomial.X+1)
noncomputable def restoreExec (a:Input):
 EvalsToInTime (TM2.step restore.program) (restore.init (false::input a))
  (some (restore.halt (LPSPSLSearchMachine.input a.1.val a.2 (representatives a.1.val (lpsSLList a.1.val)))))
  (restoreTime.eval (false::input a).length):=by
 have hr:=BitReverse.exec ((rows a.1.val (representatives a.1.val (lpsSLList a.1.val))).reverse++false::input a)
 have he:((rows a.1.val (representatives a.1.val (lpsSLList a.1.val))).reverse++false::input a).reverse=
   LPSPSLSearchMachine.input a.1.val a.2 (representatives a.1.val (lpsSLList a.1.val)):=by
  calc
   _=raw (header a.1.val a.2)++[false]++rows a.1.val (representatives a.1.val (lpsSLList a.1.val)):=by
    simp [List.reverse_append,List.reverse_cons,input_reverse,List.append_assoc]
   _=_:=by
    rw [MatrixListQuery.delimiter_raw _ (by simp [header])]
    rfl
 rw [he] at hr
 exact LPSOriginalPSLListMachine.Initializer.composeRuns retain BitReverse.machine _ _ _ retainTime (Polynomial.X+1)
  (retainExec a) (by simpa only [Polynomial.eval_add,Polynomial.eval_X,Polynomial.eval_one] using hr)
def machine:=Composition.machine (FixedLiteral.prefixMachine [false]) restore
noncomputable def time:Polynomial ℕ:=Composition.timePolynomial (FixedLiteral.prefixMachine [false]) (FixedLiteral.prefixTime [false]) restoreTime
noncomputable def exec (a:Input):
 EvalsToInTime (TM2.step machine.program) (machine.init (input a))
  (some (machine.halt (LPSPSLSearchMachine.input a.1.val a.2 (representatives a.1.val (lpsSLList a.1.val)))))
  (time.eval (input a).length):=
 LPSOriginalPSLListMachine.Initializer.composeRuns (FixedLiteral.prefixMachine [false]) restore _ _ _
  (FixedLiteral.prefixTime [false]) restoreTime (FixedLiteral.prefixExec [false] (input a)) (restoreExec a)
end QEC.Coding.TannerLiftedProduct.LPSOriginalPSLIndexMachine.Initializer
namespace QEC.Coding.TannerLiftedProduct.LPSOriginalPSLIndexMachine
open QEC.Coding.BitTuring QEC.Coding.BitTuring.UnaryArithmetic Turing StateTransition
open QEC.Coding.TannerLiftedProduct.LPSPSLSearchMachine
open scoped MatrixGroups
local instance _p2m_local_instance_70373be6ef_345:Fact (Even (Fintype.card (Fin 2))):=⟨by simp⟩
abbrev Input:=Initializer.Input
def input (a:Input):List Bool:=Initializer.input a
def output (a:Input):List Bool:=unary (((lpsPSLEnumerationEquiv a.1.val).symm (quotient a.1.val a.2)).val)
def machine:=Composition.machine Initializer.machine indexedMachine
noncomputable def time:Polynomial ℕ:=Composition.timePolynomial Initializer.machine Initializer.time indexedTime
noncomputable def exec (a:Input):
 EvalsToInTime (TM2.step machine.program) (machine.init (input a))
  (some (machine.halt (output a))) (time.eval (input a).length):=by
 have hi:=Initializer.exec a
 have hc:=indexedExec a.1.val a.2 (representatives a.1.val (lpsSLList a.1.val))
 rw [original_source_index] at hc
 exact LPSOriginalPSLListMachine.Initializer.composeRuns Initializer.machine indexedMachine _ _ _ Initializer.time indexedTime hi hc
noncomputable def outputsInTime (a:Input):
 TM2OutputsInTime machine.toFinTM2 (input a) (some (output a)) (time.eval (input a).length):=
 Machine.outputsInTime machine _ _ _ (exec a)
noncomputable def computableInPolyTime:TM2ComputableInPolyTime input id output where
 tm:=machine.toFinTM2
 inputAlphabet:=Equiv.refl Bool
 outputAlphabet:=Equiv.refl Bool
 time:=time
 outputsFun:=fun a=>by
  change TM2OutputsInTime machine.toFinTM2 (List.map id (input a)) (some (List.map id (output a))) (time.eval (input a).length)
  have h:=outputsInTime a
  dsimp only [Machine.toFinTM2] at h ⊢
  simpa only [List.map_id] using h
end QEC.Coding.TannerLiftedProduct.LPSOriginalPSLIndexMachine
namespace QEC.Coding.TannerLiftedProduct.LPSOriginalPSLIndexMachine
open QEC.Coding.BitTuring QEC.Coding.BitTuring.UnaryArithmetic Turing StateTransition FieldProjection
open QEC.Coding.TannerLiftedProduct.LPSPSLSearchMachine
open scoped MatrixGroups
local instance _p2m_local_instance_70373be6ef_394:Fact (Even (Fintype.card (Fin 2))):=⟨by simp⟩
theorem input_length_le (a:Input):(input a).length≤ 5*a.1.val+4:=by
 let:NeZero a.1.val:=⟨a.1.property.ne_zero⟩
 have h00:=ZMod.val_lt (a.2.val 0 0)
 have h01:=ZMod.val_lt (a.2.val 0 1)
 have h10:=ZMod.val_lt (a.2.val 1 0)
 have h11:=ZMod.val_lt (a.2.val 1 1)
 simp only [input,Initializer.input_eq,List.length_append,stream_length,List.sum_reverse,List.length_reverse,
  coords,LPSMatrixProductMachine.fields,List.sum_cons,List.sum_nil,List.length_cons,List.length_nil,unary_length]
 omega
noncomputable def blockTime:Polynomial ℕ:=time.comp (Polynomial.C 10*Polynomial.X+Polynomial.C 4)
noncomputable def blockExec {p:ℕ} (a:LPSResiduePrime p) (A:SL(2,ZMod a.q)):
 EvalsToInTime (TM2.step machine.program) (machine.init (input ⟨⟨a.q,a.prime⟩,A⟩))
  (some (machine.halt (output ⟨⟨a.q,a.prime⟩,A⟩))) (blockTime.eval (Fintype.card PSL(2,ZMod a.q))):=by
 have h:=exec ⟨⟨a.q,a.prime⟩,A⟩
 refine {h with steps_le_m:=h.steps_le_m.trans ?_}
 have hL:(input ⟨⟨a.q,a.prime⟩,A⟩).length≤ 10*Fintype.card PSL(2,ZMod a.q)+4:=by
  have hh:=input_length_le ⟨⟨a.q,a.prime⟩,A⟩
  have hq:=a.q_le_two_mul_card_psl
  dsimp only at hh
  omega
 simp only [blockTime,Polynomial.eval_comp,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_X]
 exact Composition.polynomial_eval_monotone time hL
noncomputable def blockOutputsInTime {p:ℕ} (a:LPSResiduePrime p) (A:SL(2,ZMod a.q)):
 TM2OutputsInTime machine.toFinTM2 (input ⟨⟨a.q,a.prime⟩,A⟩) (some (output ⟨⟨a.q,a.prime⟩,A⟩))
  (blockTime.eval (Fintype.card PSL(2,ZMod a.q))):=
 Machine.outputsInTime machine _ _ _ (blockExec a A)
end QEC.Coding.TannerLiftedProduct.LPSOriginalPSLIndexMachine


