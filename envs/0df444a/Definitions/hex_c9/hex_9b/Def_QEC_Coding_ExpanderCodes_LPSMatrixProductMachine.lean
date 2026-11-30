-- Prove2me | Definitions.hex_c9.hex_9b.Def_QEC_Coding_ExpanderCodes_LPSMatrixProductMachine
-- name    : QEC_Coding_ExpanderCodes_LPSMatrixProductMachine
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-07T09:57:46.952494+00:00
-- url     : https://prove2.me/theorems/c99b28e0-f089-4099-b446-300c91ec70b4
-- title:
--   LPSMatrix Product Machine
-- statement:
--   Definitions and structural lemmas for LPSMatrix Product Machine, from The Lean-QECert contributors's pinned Lean-QECert development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/ExpanderCodes/LPSMatrixProductMachine.lean

import Definitions.hex_9e.hex_f5.Def_QEC_Coding_BitTuring_UnaryMatrixProduct
import Definitions.hex_09.hex_43.Def_QEC_Coding_ExpanderCodes_LPSInverseMachine
import Definitions.hex_72.hex_8b.Def_QEC_Coding_ExpanderCodes_LPSVertexEnumeration
import Theorems.hex_3e.hex_be.Thm_QEC_Coding_BitTuring_UnaryArithmetic_FieldProjection_stream_length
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
namespace QEC.Coding.TannerLiftedProduct.LPSMatrixProductMachine
open QEC.Coding.BitTuring QEC.Coding.BitTuring.UnaryArithmetic
open Turing StateTransition
open scoped MatrixGroups
def fields (q:ℕ) (A:Matrix (Fin 2) (Fin 2) (ZMod q)) : List ℕ :=
  [(A 0 0).val,(A 0 1).val,(A 1 0).val,(A 1 1).val]
def input (q:ℕ) (A B:Matrix (Fin 2) (Fin 2) (ZMod q)) : List Bool :=
  FieldProjection.stream (fields q A++fields q B++[q])
def output (q:ℕ) (A B:Matrix (Fin 2) (Fin 2) (ZMod q)) : List Bool :=
  FieldProjection.raw (fields q (A*B))
theorem product_fields (q:ℕ) (hq:0<q) (A B:Matrix (Fin 2) (Fin 2) (ZMod q)) :
    fields q (A*B)=
      [((A 0 0).val*(B 0 0).val+(A 0 1).val*(B 1 0).val)%q,
       ((A 0 0).val*(B 0 1).val+(A 0 1).val*(B 1 1).val)%q,
       ((A 1 0).val*(B 0 0).val+(A 1 1).val*(B 1 0).val)%q,
       ((A 1 0).val*(B 0 1).val+(A 1 1).val*(B 1 1).val)%q] := by
  let : NeZero q:=⟨hq.ne'⟩
  have hv (x y z w:ZMod q) : (x*y+z*w).val=(x.val*y.val+z.val*w.val)%q := by
    have hc:((x.val*y.val+z.val*w.val:ℕ):ZMod q)=x*y+z*w := by
      simp only [Nat.cast_add,Nat.cast_mul,ZMod.natCast_zmod_val]
    rw [←hc,ZMod.val_natCast]
  simp only [fields,Matrix.mul_apply,Fin.sum_univ_two,hv]
noncomputable def polyExec (q:ℕ) (hq:0<q) (A B:Matrix (Fin 2) (Fin 2) (ZMod q)) :
    EvalsToInTime (TM2.step ModularMatrixProduct.productMachine.program)
      (ModularMatrixProduct.productMachine.init (input q A B))
      (some (ModularMatrixProduct.productMachine.halt (output q A B)))
      (ModularMatrixProduct.time.eval (input q A B).length) := by
  have h:=ModularMatrixProduct.polyExec (A 0 0).val (A 0 1).val (A 1 0).val (A 1 1).val
    (B 0 0).val (B 0 1).val (B 1 0).val (B 1 1).val q hq
  rw [output,product_fields q hq]
  simpa only [input,fields,List.cons_append,List.nil_append] using h
noncomputable def outputsInTime (q:ℕ) (hq:0<q) (A B:Matrix (Fin 2) (Fin 2) (ZMod q)) :
    TM2OutputsInTime ModularMatrixProduct.productMachine.toFinTM2 (input q A B)
      (some (output q A B)) (ModularMatrixProduct.time.eval (input q A B).length) :=
  Machine.outputsInTime ModularMatrixProduct.productMachine _ _ _ (polyExec q hq A B)
noncomputable def slExec (q:ℕ) (hq:0<q) (A B:SL(2,ZMod q)) :
    EvalsToInTime (TM2.step ModularMatrixProduct.productMachine.program)
      (ModularMatrixProduct.productMachine.init (input q A.val B.val))
      (some (ModularMatrixProduct.productMachine.halt (FieldProjection.raw (fields q (A*B).val))))
      (ModularMatrixProduct.time.eval (input q A.val B.val).length) :=
  polyExec q hq A.val B.val
noncomputable def carrierTime : Polynomial ℕ := ModularMatrixProduct.time.comp
  (Polynomial.C 18*Polynomial.X+Polynomial.C 9)
noncomputable def carrierExec {p:ℕ} (a:LPSResiduePrime p) (A B:SL(2,ZMod a.q)) :
    EvalsToInTime (TM2.step ModularMatrixProduct.productMachine.program)
      (ModularMatrixProduct.productMachine.init (input a.q A.val B.val))
      (some (ModularMatrixProduct.productMachine.halt (FieldProjection.raw (fields a.q (A*B).val))))
      (carrierTime.eval (Fintype.card PSL(2,ZMod a.q))) := by
  have h:=slExec a.q a.prime.pos A B
  refine {h with steps_le_m:=h.steps_le_m.trans ?_}
  let : NeZero a.q:=⟨a.prime.pos.ne'⟩
  have hbound:(input a.q A.val B.val).length≤18*Fintype.card PSL(2,ZMod a.q)+9 := by
    have hq:=a.q_le_two_mul_card_psl
    have h00:=ZMod.val_lt (A.val 0 0)
    have h01:=ZMod.val_lt (A.val 0 1)
    have h10:=ZMod.val_lt (A.val 1 0)
    have h11:=ZMod.val_lt (A.val 1 1)
    have h20:=ZMod.val_lt (B.val 0 0)
    have h21:=ZMod.val_lt (B.val 0 1)
    have h30:=ZMod.val_lt (B.val 1 0)
    have h31:=ZMod.val_lt (B.val 1 1)
    simp only [input,fields,List.cons_append,List.nil_append,FieldProjection.stream_length,
      List.sum_cons,List.sum_nil,List.length_cons,List.length_nil]
    omega
  simp only [carrierTime,Polynomial.eval_comp,Polynomial.eval_add,Polynomial.eval_mul,
    Polynomial.eval_C,Polynomial.eval_X]
  exact Composition.polynomial_eval_monotone ModularMatrixProduct.time hbound
end QEC.Coding.TannerLiftedProduct.LPSMatrixProductMachine
namespace QEC.Coding.TannerLiftedProduct.LPSMatrixProductMachine
open QEC.Coding.BitTuring QEC.Coding.BitTuring.UnaryArithmetic
open Turing StateTransition
open scoped MatrixGroups
noncomputable def slOutputsInTime (q:ℕ) (hq:0<q) (A B:SL(2,ZMod q)) :
    TM2OutputsInTime ModularMatrixProduct.productMachine.toFinTM2 (input q A.val B.val)
      (some (FieldProjection.raw (fields q (A*B).val)))
      (ModularMatrixProduct.time.eval (input q A.val B.val).length) :=
  Machine.outputsInTime ModularMatrixProduct.productMachine _ _ _ (slExec q hq A B)
noncomputable def carrierOutputsInTime {p:ℕ} (a:LPSResiduePrime p) (A B:SL(2,ZMod a.q)) :
    TM2OutputsInTime ModularMatrixProduct.productMachine.toFinTM2 (input a.q A.val B.val)
      (some (FieldProjection.raw (fields a.q (A*B).val)))
      (carrierTime.eval (Fintype.card PSL(2,ZMod a.q))) :=
  Machine.outputsInTime ModularMatrixProduct.productMachine _ _ _ (carrierExec a A B)
end QEC.Coding.TannerLiftedProduct.LPSMatrixProductMachine


