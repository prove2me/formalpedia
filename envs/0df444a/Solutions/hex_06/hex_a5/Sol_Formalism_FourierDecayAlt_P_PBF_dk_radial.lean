-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.PBF.dk_radial
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T19:07:49.142321+00:00
-- url     : https://prove2.me/submissions/eb209eb2-f7f1-498a-bad6-dbb1530cc58b

import Definitions.hex_a3.hex_26.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PairLevZeroIndep
import Definitions.hex_66.hex_05.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LevelFormSesquilinearFiniteClass
import Definitions.hex_0f.hex_02.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SesquilinearLevelZeroPairing
import Theorems.hex_e0.hex_92.Thm_Formalism_FourierDecayAlt_P_PBF_gen_mem_adjB
import Theorems.hex_fe.hex_7b.Thm_Formalism_FourierDecayAlt_P_PBF_jl_mem
import Theorems.hex_55.hex_be.Thm_CCRuleCW_apO_cons
import Theorems.hex_43.hex_a7.Thm_CCRuleCW_apO_nil
import Theorems.hex_5f.hex_51.Thm_Formalism_DoubleCosetMeasures_P_Phase_blk_revF
import Theorems.hex_30.hex_99.Thm_Formalism_DoubleCosetMeasures_P_Phase_revF_revF
import Theorems.hex_c2.hex_12.Thm_Formalism_DoubleCosetMeasures_P_Phase_revF_val
import Theorems.hex_29.hex_6d.Thm_Formalism_FourierDecayAlt_P_A5x5_mv_apply
import Theorems.hex_d7.hex_3a.Thm_Formalism_FourierDecayAlt_P_AdicNeighbourhood_Near_prod
import Theorems.hex_83.hex_fa.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_first_eq_one
import Theorems.hex_41.hex_66.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_last_eq_zero
import Theorems.hex_b4.hex_49.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_restriction_zero
import Theorems.hex_91.hex_90.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_first_eq_zero
import Theorems.hex_19.hex_e8.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_last
import Theorems.hex_fa.hex_ca.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_restriction_zero
import Theorems.hex_31.hex_23.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_F
import Theorems.hex_b8.hex_32.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_L
import Theorems.hex_45.hex_b8.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_res
import Theorems.hex_14.hex_fc.Thm_Formalism_FourierDecayAlt_P_BetaSesquilinearity_Pr_mono
import Theorems.hex_0c.hex_55.Thm_Formalism_FourierDecayAlt_P_CapelliAbstractCharacter_IsPol_map
import Theorems.hex_24.hex_93.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_DB_mono
import Theorems.hex_43.hex_7e.Thm_Formalism_FourierDecayAlt_P_FiniteSumLocalExpansion_conv
import Theorems.hex_a3.hex_2e.Thm_Formalism_FourierDecayAlt_P_HermitianFormFactor_Frame_mp
import Theorems.hex_89.hex_4b.Thm_Formalism_FourierDecayAlt_P_InverseBoundedFixedPoint_LW_prod
import Theorems.hex_0b.hex_4e.Thm_Formalism_FourierDecayAlt_P_JCx2_form_zero_indep
import Theorems.hex_a2.hex_f2.Thm_Formalism_FourierDecayAlt_P_JFxE_Rep_mono
import Theorems.hex_64.hex_72.Thm_Formalism_FourierDecayAlt_P_Jx1_conv
import Theorems.hex_b7.hex_49.Thm_Formalism_FourierDecayAlt_P_LeftDerivativeCurves_Comm_symm
import Theorems.hex_29.hex_cc.Thm_Formalism_FourierDecayAlt_P_MAx1_WeylSymmetry_Ent_prod
import Theorems.hex_1b.hex_73.Thm_Formalism_FourierDecayAlt_P_MAx1_form
import Theorems.hex_4c.hex_b4.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_Bd_mono
import Theorems.hex_ae.hex_fc.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_Cl_mono
import Theorems.hex_9f.hex_d7.Thm_Formalism_FourierDecayAlt_P_Mx2_form
import Theorems.hex_a2.hex_8f.Thm_Formalism_FourierDecayAlt_P_Mx3_mono
import Theorems.hex_c1.hex_4c.Thm_Formalism_FourierDecayAlt_P_Mx4_mono
import Theorems.hex_a2.hex_3d.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPolyS_prod
import Theorems.hex_9a.hex_b7.Thm_Formalism_FourierDecayAlt_P_Mx8_Ent_prod
import Theorems.hex_fe.hex_f3.Thm_Formalism_FourierDecayAlt_P_NFRadRedLocSec_pt
import Theorems.hex_e4.hex_16.Thm_Formalism_FourierDecayAlt_P_OrbitalIntegralReduction_Bd_mono
import Theorems.hex_3b.hex_81.Thm_Formalism_FourierDecayAlt_P_OrbitalIntegralReduction_Bd_mul_mem
import Theorems.hex_9a.hex_ff.Thm_Formalism_FourierDecayAlt_P_OrbitalIntegralReduction_Bd_prod
import Theorems.hex_2f.hex_dc.Thm_Formalism_FourierDecayAlt_P_OrbitalIntegralReduction_Sm_mono
import Theorems.hex_40.hex_31.Thm_Formalism_FourierDecayAlt_P_OrbitalIntegralReduction_Sm_mul_mem
import Theorems.hex_74.hex_b7.Thm_Formalism_FourierDecayAlt_P_PBF_dk_partial
import Theorems.hex_2c.hex_88.Thm_Formalism_FourierDecayAlt_P_PBF_form_eq_pairS
import Theorems.hex_1d.hex_17.Thm_Formalism_FourierDecayAlt_P_PBF_isStart_QQi
import Theorems.hex_37.hex_d9.Thm_Formalism_FourierDecayAlt_P_PBF_ps_mem_at
import Theorems.hex_69.hex_9e.Thm_Formalism_FourierDecayAlt_P_PBF_rrw_mem_at
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_8c.hex_3d.Thm_Formalism_FourierDecayAlt_P_Qx7_AllP_mono
import Theorems.hex_d6.hex_6c.Thm_Formalism_FourierDecayAlt_P_S3x2_coe_phi
import Theorems.hex_05.hex_6c.Thm_Formalism_FourierDecayAlt_P_S3x3_block11_levi_embedding
import Theorems.hex_a1.hex_4b.Thm_Formalism_FourierDecayAlt_P_S3x3_block11_levi_embedding_mul
import Theorems.hex_0c.hex_25.Thm_Formalism_FourierDecayAlt_P_S3x3_block11_map
import Theorems.hex_a7.hex_ba.Thm_Formalism_FourierDecayAlt_P_S3x3_block11_mul_levi_embedding
import Theorems.hex_f4.hex_7a.Thm_Formalism_FourierDecayAlt_P_S3x3_block12_levi_embedding
import Theorems.hex_cf.hex_3f.Thm_Formalism_FourierDecayAlt_P_S3x3_block12_levi_embedding_mul
import Theorems.hex_57.hex_92.Thm_Formalism_FourierDecayAlt_P_S3x3_block12_map
import Theorems.hex_69.hex_5c.Thm_Formalism_FourierDecayAlt_P_S3x3_block12_mul_levi_embedding
import Theorems.hex_ce.hex_ff.Thm_Formalism_FourierDecayAlt_P_S3x3_block13_levi_embedding
import Theorems.hex_16.hex_fb.Thm_Formalism_FourierDecayAlt_P_S3x3_block13_levi_embedding_mul
import Theorems.hex_35.hex_ab.Thm_Formalism_FourierDecayAlt_P_S3x3_block13_map
import Theorems.hex_88.hex_3e.Thm_Formalism_FourierDecayAlt_P_S3x3_block13_mul_levi_embedding
import Theorems.hex_32.hex_cb.Thm_Formalism_FourierDecayAlt_P_S3x3_block21_levi_embedding
import Theorems.hex_25.hex_9d.Thm_Formalism_FourierDecayAlt_P_S3x3_block21_levi_embedding_mul
import Theorems.hex_14.hex_77.Thm_Formalism_FourierDecayAlt_P_S3x3_block21_map
import Theorems.hex_1f.hex_f2.Thm_Formalism_FourierDecayAlt_P_S3x3_block21_mul_levi_embedding
import Theorems.hex_fa.hex_2b.Thm_Formalism_FourierDecayAlt_P_S3x3_block22_levi_embedding
import Theorems.hex_e8.hex_47.Thm_Formalism_FourierDecayAlt_P_S3x3_block22_levi_embedding_mul
import Theorems.hex_b9.hex_4b.Thm_Formalism_FourierDecayAlt_P_S3x3_block22_map
import Theorems.hex_c1.hex_1d.Thm_Formalism_FourierDecayAlt_P_S3x3_block22_mul_levi_embedding
import Theorems.hex_59.hex_24.Thm_Formalism_FourierDecayAlt_P_S3x3_block23_levi_embedding
import Theorems.hex_b4.hex_ec.Thm_Formalism_FourierDecayAlt_P_S3x3_block23_levi_embedding_mul
import Theorems.hex_d7.hex_be.Thm_Formalism_FourierDecayAlt_P_S3x3_block23_map
import Theorems.hex_26.hex_71.Thm_Formalism_FourierDecayAlt_P_S3x3_block23_mul_levi_embedding
import Theorems.hex_7a.hex_5d.Thm_Formalism_FourierDecayAlt_P_S3x3_block31_levi_embedding
import Theorems.hex_35.hex_15.Thm_Formalism_FourierDecayAlt_P_S3x3_block31_levi_embedding_mul
import Theorems.hex_75.hex_e4.Thm_Formalism_FourierDecayAlt_P_S3x3_block31_map
import Theorems.hex_f7.hex_12.Thm_Formalism_FourierDecayAlt_P_S3x3_block31_mul_levi_embedding
import Theorems.hex_ef.hex_48.Thm_Formalism_FourierDecayAlt_P_S3x3_block32_levi_embedding
import Theorems.hex_f4.hex_80.Thm_Formalism_FourierDecayAlt_P_S3x3_block32_levi_embedding_mul
import Theorems.hex_20.hex_4c.Thm_Formalism_FourierDecayAlt_P_S3x3_block32_map
import Theorems.hex_dd.hex_64.Thm_Formalism_FourierDecayAlt_P_S3x3_block32_mul_levi_embedding
import Theorems.hex_23.hex_ad.Thm_Formalism_FourierDecayAlt_P_S3x3_block33_levi_embedding
import Theorems.hex_f4.hex_4b.Thm_Formalism_FourierDecayAlt_P_S3x3_block33_levi_embedding_mul
import Theorems.hex_0f.hex_d6.Thm_Formalism_FourierDecayAlt_P_S3x3_block33_map
import Theorems.hex_93.hex_2c.Thm_Formalism_FourierDecayAlt_P_S3x3_block33_mul_levi_embedding
import Theorems.hex_86.hex_95.Thm_Formalism_FourierDecayAlt_P_S3x7_border_cc
import Theorems.hex_e1.hex_f0.Thm_Formalism_FourierDecayAlt_P_S3x7_border_cl
import Theorems.hex_9f.hex_a9.Thm_Formalism_FourierDecayAlt_P_S3x7_border_lc
import Theorems.hex_9a.hex_eb.Thm_Formalism_FourierDecayAlt_P_S3x7_border_ll
import Theorems.hex_ae.hex_8a.Thm_Formalism_FourierDecayAlt_P_SignAntidiagonal_pe_val
import Theorems.hex_42.hex_b6.Thm_Formalism_FourierDecayAlt_P_SignAntidiagonal_ps_val
import Theorems.hex_8b.hex_24.Thm_Formalism_FourierDecayAlt_P_StabilizerDisintegration_RE_rearr_apply
import Theorems.hex_85.hex_8b.Thm_Formalism_FourierDecayAlt_P_StationaryPhaseModel_Sym_mono
import Theorems.hex_e7.hex_66.Thm_Formalism_FourierDecayAlt_P_Ux5_EB_mono
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_74.hex_6e.Thm_NFOne_sg_val
import Theorems.hex_98.hex_66.Thm_PI_PolynomialProperness_GN_mul_mem
import Theorems.hex_36.hex_1d.Thm_PI_QnWCellW_cN_val
import Theorems.hex_69.hex_02.Thm_PI_UnitaryGroupMassFormula_UsCompose_Bd_mono
import Theorems.hex_a2.hex_81.Thm_ReciprocityTheory_ChartRestriction_DS_Xi_FormulaFAux_d_e_e
import Theorems.hex_a2.hex_66.Thm_ReciprocityTheory_ChartRestriction_DS_Xi_FormulaFAux_d_e_es
import Theorems.hex_61.hex_dd.Thm_ReciprocityTheory_ChartRestriction_DS_Xi_FormulaFAux_d_e_l
import Theorems.hex_8f.hex_2e.Thm_ReciprocityTheory_ChartRestriction_DS_Xi_FormulaFAux_d_es_e
import Theorems.hex_fb.hex_02.Thm_ReciprocityTheory_ChartRestriction_DS_Xi_FormulaFAux_d_es_es
import Theorems.hex_8f.hex_49.Thm_ReciprocityTheory_ChartRestriction_DS_Xi_FormulaFAux_d_es_l
import Theorems.hex_f3.hex_4e.Thm_ReciprocityTheory_ChartRestriction_DS_Xi_FormulaFAux_d_l_e
import Theorems.hex_53.hex_b9.Thm_ReciprocityTheory_ChartRestriction_DS_Xi_FormulaFAux_d_l_es
import Theorems.hex_ed.hex_e4.Thm_ReciprocityTheory_ChartRestriction_DS_Xi_StepA_lift_last
import Theorems.hex_54.hex_47.Thm_ReciprocityTheory_ChartRestriction_DS_Xi_StepA_lift_mp
import Theorems.hex_eb.hex_9e.Thm_ReciprocityTheory_ChartRestriction_DS_Xi_StepA_lift_zero_pos
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] CCRuleCW.apO_cons
attribute [local simp] CCRuleCW.apO_nil
attribute [local simp] Formalism.DoubleCosetMeasures.P.Phase.blk_revF
attribute [local simp] Formalism.DoubleCosetMeasures.P.Phase.revF_revF
attribute [local simp] Formalism.DoubleCosetMeasures.P.Phase.revF_val
attribute [local simp] Formalism.FourierDecayAlt.P.A5x5.mv_apply
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.base_vector_first_eq_one
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.base_vector_last_eq_zero
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.base_vector_restriction_zero
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.dual_base_vector_first_eq_zero
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.dual_base_vector_last
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.dual_base_vector_restriction_zero
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.lift_F
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.lift_L
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.lift_res
attribute [local simp] Formalism.FourierDecayAlt.P.S3x2.coe_phi
attribute [local simp] Formalism.FourierDecayAlt.P.S3x3.block11_levi_embedding
attribute [local simp] Formalism.FourierDecayAlt.P.S3x3.block11_levi_embedding_mul
attribute [local simp] Formalism.FourierDecayAlt.P.S3x3.block11_map
attribute [local simp] Formalism.FourierDecayAlt.P.S3x3.block11_mul_levi_embedding
attribute [local simp] Formalism.FourierDecayAlt.P.S3x3.block12_levi_embedding
attribute [local simp] Formalism.FourierDecayAlt.P.S3x3.block12_levi_embedding_mul
attribute [local simp] Formalism.FourierDecayAlt.P.S3x3.block12_map
attribute [local simp] Formalism.FourierDecayAlt.P.S3x3.block12_mul_levi_embedding
attribute [local simp] Formalism.FourierDecayAlt.P.S3x3.block13_levi_embedding
attribute [local simp] Formalism.FourierDecayAlt.P.S3x3.block13_levi_embedding_mul
attribute [local simp] Formalism.FourierDecayAlt.P.S3x3.block13_map
attribute [local simp] Formalism.FourierDecayAlt.P.S3x3.block13_mul_levi_embedding
attribute [local simp] Formalism.FourierDecayAlt.P.S3x3.block21_levi_embedding
attribute [local simp] Formalism.FourierDecayAlt.P.S3x3.block21_levi_embedding_mul
attribute [local simp] Formalism.FourierDecayAlt.P.S3x3.block21_map
attribute [local simp] Formalism.FourierDecayAlt.P.S3x3.block21_mul_levi_embedding
attribute [local simp] Formalism.FourierDecayAlt.P.S3x3.block22_levi_embedding
attribute [local simp] Formalism.FourierDecayAlt.P.S3x3.block22_levi_embedding_mul
attribute [local simp] Formalism.FourierDecayAlt.P.S3x3.block22_map
attribute [local simp] Formalism.FourierDecayAlt.P.S3x3.block22_mul_levi_embedding
attribute [local simp] Formalism.FourierDecayAlt.P.S3x3.block23_levi_embedding
attribute [local simp] Formalism.FourierDecayAlt.P.S3x3.block23_levi_embedding_mul
attribute [local simp] Formalism.FourierDecayAlt.P.S3x3.block23_map
attribute [local simp] Formalism.FourierDecayAlt.P.S3x3.block23_mul_levi_embedding
attribute [local simp] Formalism.FourierDecayAlt.P.S3x3.block31_levi_embedding
attribute [local simp] Formalism.FourierDecayAlt.P.S3x3.block31_levi_embedding_mul
attribute [local simp] Formalism.FourierDecayAlt.P.S3x3.block31_map
attribute [local simp] Formalism.FourierDecayAlt.P.S3x3.block31_mul_levi_embedding
attribute [local simp] Formalism.FourierDecayAlt.P.S3x3.block32_levi_embedding
attribute [local simp] Formalism.FourierDecayAlt.P.S3x3.block32_levi_embedding_mul
attribute [local simp] Formalism.FourierDecayAlt.P.S3x3.block32_map
attribute [local simp] Formalism.FourierDecayAlt.P.S3x3.block32_mul_levi_embedding
attribute [local simp] Formalism.FourierDecayAlt.P.S3x3.block33_levi_embedding
attribute [local simp] Formalism.FourierDecayAlt.P.S3x3.block33_levi_embedding_mul
attribute [local simp] Formalism.FourierDecayAlt.P.S3x3.block33_map
attribute [local simp] Formalism.FourierDecayAlt.P.S3x3.block33_mul_levi_embedding
attribute [local simp] Formalism.FourierDecayAlt.P.S3x7.border_cc
attribute [local simp] Formalism.FourierDecayAlt.P.S3x7.border_cl
attribute [local simp] Formalism.FourierDecayAlt.P.S3x7.border_lc
attribute [local simp] Formalism.FourierDecayAlt.P.S3x7.border_ll
attribute [local simp] Formalism.FourierDecayAlt.P.SignAntidiagonal.pe_val
attribute [local simp] Formalism.FourierDecayAlt.P.SignAntidiagonal.ps_val
attribute [local simp] Formalism.FourierDecayAlt.P.StabilizerDisintegration.RE.rearr_apply
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] NFOne.sg_val
attribute [local simp] PI.QnWCellW.cN_val
attribute [local simp] ReciprocityTheory.ChartRestriction.DS.Xi.FormulaFAux.d_e_e
attribute [local simp] ReciprocityTheory.ChartRestriction.DS.Xi.FormulaFAux.d_e_es
attribute [local simp] ReciprocityTheory.ChartRestriction.DS.Xi.FormulaFAux.d_e_l
attribute [local simp] ReciprocityTheory.ChartRestriction.DS.Xi.FormulaFAux.d_es_e
attribute [local simp] ReciprocityTheory.ChartRestriction.DS.Xi.FormulaFAux.d_es_es
attribute [local simp] ReciprocityTheory.ChartRestriction.DS.Xi.FormulaFAux.d_es_l
attribute [local simp] ReciprocityTheory.ChartRestriction.DS.Xi.FormulaFAux.d_l_e
attribute [local simp] ReciprocityTheory.ChartRestriction.DS.Xi.FormulaFAux.d_l_es
attribute [local simp] ReciprocityTheory.ChartRestriction.DS.Xi.StepA.lift_last
attribute [local simp] ReciprocityTheory.ChartRestriction.DS.Xi.StepA.lift_mp
attribute [local simp] ReciprocityTheory.ChartRestriction.DS.Xi.StepA.lift_zero_pos



set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PBF
open Finset Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.P5 Formalism.FourierDecayAlt.P5.HerA Formalism.FourierDecayAlt.Q Formalism.QuantumDeterminants
open scoped ComplexConjugate ComplexOrder
noncomputable section
variable {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wp] [FiniteDimensional ℂ Wq] {S : Type} [Fintype S] [DecidableEq S]
  {P : M.Par} {z z' : Fin (2 * P.r + P.k + 1) → ℂ} {π : Mx P.k P.r → (Wp →L[ℂ] Wp)}
  {π' : Mx P.k P.r → (Wq →L[ℂ] Wq)} {μ : MeasureTheory.Measure (Mt P.k P.r)}
  {L : R.LevelData (Pr (RadSp P.k P.r z z' π π')) P.r} {st : Fr.Start (Pr (RadSp P.k P.r z z' π π'))} {l0 : ℕ}
  {K : Fin (P.r + 1) → Submodule ℂ (RadSp P.k P.r z z' π π')}
namespace Formalism.FourierDecayAlt.P.PBF
theorem _root_.solution {X : ActualOps P.k P.r z z' π π'} (hD : IsData P z z' π π' X μ L st l0)
    (hThm : ThmPOn (S := S) P z z' π π' μ L st K l0) (Pts : Set ℝ)
    (hPts : ∀ Y ∈ Pts, ∃ s0 : S, WordOK P z z' π π' st l0 [(⟨true, s0, (Y : ℂ)⟩ : Letter ℂ S)])
    (w Lw : List (Letter ℂ S)) (hDK : FormPairingAction.DKHyp (M.qC P) w Lw)
    (hOK1 : WordOK P z z' π π' st l0 (Lw ++ w)) (hOK2 : WordOK P z z' π π' st l0 (Lw.map dl ++ w))
    (hP1 : ∀ l ∈ Lw ++ w, ∃ Y ∈ Pts, l.pt = (Y : ℂ)) (hP2 : ∀ l ∈ Lw, ∃ Y ∈ Pts, l.pt + 1 = (Y : ℂ))
    (X₁ X₂ : Ix S → RadSp P.k P.r z z' π π') (h1 : ∀ e, X₁ e ∈ Ucls (K 0) (Gen L st Pts))
    (h2 : ∀ e, X₂ e ∈ Ucls (K 0) (Gen L st Pts)) :
    (form μ 0 (P5.act (RRi L st 0 (Lw ++ w)) X₁) X₁ 0).im = 0 ∧
    0 ≤ (form μ 0 (P5.act (RRi L st 0 (Lw ++ w)) X₁) X₁ 0).re ∧
    (form μ 0 (P5.act (RRi L st 0 (Lw.map dl ++ w)) X₂) X₂ 0).im = 0 ∧
    0 ≤ (form μ 0 (P5.act (RRi L st 0 (Lw.map dl ++ w)) X₂) X₂ 0).re ∧
    ‖pairS (bet μ) (actP (JL Lw * RRw (QQi L st 0) w) X₁) X₂‖ ^ 2 ≤
      (form μ 0 (P5.act (RRi L st 0 (Lw ++ w)) X₁) X₁ 0 *
        form μ 0 (P5.act (RRi L st 0 (Lw.map dl ++ w)) X₂) X₂ 0 /
        (Lw.map fun l => qw (M.qC P) w l.pt).prod).re := by
  have hS := isStart_QQi P z z' π π' X μ L st l0 hD 0
  have hK := sesquilinear_level_zero_pairing hThm
  have hle := Ucls_le (K 0) (Gen L st Pts)
  have hU := hK.mono hle
  have hGen : ∀ Y ∈ Pts, ∀ i j, QQi L st 0 (Y : ℂ) i j ∈ adjB _ (bet μ) hU := fun Y hY i j =>
    gen_mem_adjB hThm hS Pts hPts ⟨Y, hY, i, j, rfl⟩
  have hat : ∀ Y : ℂ, (∃ Y' ∈ Pts, Y = (Y' : ℂ)) → ∀ i j, QQi L st 0 Y i j ∈ adjB _ (bet μ) hU := by
    rintro Y ⟨Y', hY', rfl⟩ i j; exact hGen Y' hY' i j
  have hPs : Ps (QQi L st 0) (M.qC P) w Lw ∈ entSub (adjB _ (bet μ) hU) := by
    refine ps_mem_at _ _ _ _ fun l hl a b => ⟨fun _ => hat _ (hP2 l hl) a b, fun hneg => ?_⟩
    have := hDK.1 l hl
    rw [this] at hneg; exact absurd hneg (by decide)
  have hRRe : RRw (QQi L st 0) (Lw ++ w) ∈ entSub (adjB _ (bet μ) hU) :=
    rrw_mem_at _ _ fun l hl a b => hat _ (hP1 l hl) a b
  have hRRe2 : RRw (QQi L st 0) (Lw.map dl ++ w) ∈ entSub (adjB _ (bet μ) hU) := by
    refine rrw_mem_at _ _ fun l hl a b => hat _ ?_ a b
    rcases List.mem_append.mp hl with h | h
    · obtain ⟨l', hl', rfl⟩ := List.mem_map.mp h
      have hp := hDK.1 l' hl'
      obtain ⟨Y, hY, e⟩ := hP2 l' hl'
      refine ⟨Y, hY, ?_⟩
      simp [dl, hp, e]
    · exact hP1 l (List.mem_append_right _ h)
  have hRRw : RRw (QQi L st 0) w ∈ entSub (adjB _ (bet μ) hU) :=
    rrw_mem_at _ _ fun l hl a b => hat _ (hP1 l (List.mem_append_right _ hl)) a b
  have hJR : JL Lw * RRw (QQi L st 0) w ∈ entSub (adjB _ (bet μ) hU) := (entSub _).mul_mem (jl_mem Lw) hRRw
  have pres : ∀ {M : SlopeTestRemainingChoices S (Pr (RadSp P.k P.r z z' π π'))}, M ∈ entSub (adjB _ (bet μ) hU) →
      ∀ a b, ∀ x ∈ Ucls (K 0) (Gen L st Pts), (M a b).1 x ∈ Ucls (K 0) (Gen L st Pts) :=
    fun hM a b x hx => (hM a b).1 x hx
  have hSq := sesqOn_form (S := S) hThm
  have conv : ∀ (Y₁ Y₂ : Ix S → RadSp P.k P.r z z' π π'), InU (Ucls (K 0) (Gen L st Pts)) Y₁ →
      InU (Ucls (K 0) (Gen L st Pts)) Y₂ → form μ 0 Y₁ Y₂ 0 = pairS (bet μ) Y₁ Y₂ := by
    intro Y₁ Y₂ hY₁ hY₂
    rw [Formalism.FourierDecayAlt.P.JCx2.form_zero_indep μ Y₁ Y₂ 0 (fun _ => 1)]
    exact form_eq_pairS μ (K 0) _ hSq Y₁ Y₂ (fun a => hle (hY₁ a)) (fun a => hle (hY₂ a))
  have posOf : ∀ u : List (Letter ℂ S), WordOK P z z' π π' st l0 u →
      RRw (QQi L st 0) u ∈ entSub (adjB _ (bet μ) hU) → ∀ Y : Ix S → RadSp P.k P.r z z' π π',
      InU (Ucls (K 0) (Gen L st Pts)) Y →
      0 ≤ (pairS (bet μ) (actP (RRw (QQi L st 0) u) Y) Y).re ∧ (pairS (bet μ) (actP (RRw (QQi L st 0) u) Y) Y).im = 0 := by
    intro u hu hM Y hY
    have hn := ((hThm u hu).2.2 0 (fun _ => 1) constant_one_mem_nonvanishing).2 Y (fun a _ => hle (hY a))
    have e : RRform L st μ 0 u Y Y (fun _ => 1) = pairS (bet μ) (actP (RRw (QQi L st 0) u) Y) Y :=
      form_eq_pairS μ (K 0) _ hSq _ _ (fun a => hle (blockMulVec_apply_mem (pres hM) hY a)) (fun a => hle (hY a))
    beta_reduce at hn
    rw [e] at hn
    exact ⟨(Complex.nonneg_iff.mp hn).1, (Complex.nonneg_iff.mp hn).2.symm⟩
  have hPos := posOf _ hOK1 hRRe
  have hPos2 := posOf _ hOK2 hRRe2 X₂ h2
  have dk := dk_partial hU (QQi L st 0) (M.qC P) w Lw hS hDK hPs (pres hRRe) hPos X₁ X₂ h1 h2
  have hP1' := hPos X₁ h1
  have eA : form μ 0 (P5.act (RRi L st 0 (Lw ++ w)) X₁) X₁ 0 = pairS (bet μ) (actP (RRw (QQi L st 0) (Lw ++ w)) X₁) X₁ :=
    conv _ _ (blockMulVec_apply_mem (pres hRRe) h1) h1
  have eB : form μ 0 (P5.act (RRi L st 0 (Lw.map dl ++ w)) X₂) X₂ 0 =
      pairS (bet μ) (actP (RRw (QQi L st 0) (Lw.map dl ++ w)) X₂) X₂ :=
    conv _ _ (blockMulVec_apply_mem (pres hRRe2) h2) h2
  rw [eA, eB]
  exact ⟨hP1'.2, hP1'.1, hPos2.2, hPos2.1, dk.2⟩
end Formalism.FourierDecayAlt.P.PBF
