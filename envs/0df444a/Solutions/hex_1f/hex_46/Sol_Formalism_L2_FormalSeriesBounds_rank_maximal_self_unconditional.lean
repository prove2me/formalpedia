-- Prove2me | solution 1 for Formalism.L2.FormalSeriesBounds.rank_maximal_self_unconditional
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T16:41:24.028362+00:00
-- url     : https://prove2.me/submissions/7a0bf4e8-9ea0-4b3c-b518-d10262ac66c1

import Definitions.hex_9a.hex_dc.Def_Formalism_LocalToGlobal_CharacterGerms_RankMaximalSelfOfProjection
import Definitions.hex_60.hex_81.Def_Formalism_LocalToGlobal_CharacterGerms_LinearPartUnitFrobenius
import Definitions.hex_1d.hex_3f.Def_Formalism_LocalToGlobal_CharacterGerms_ConstantZeroMultiplicationPair
import Definitions.hex_aa.hex_3d.Def_Formalism_LocalToGlobal_CharacterGerms_FunEqCoreHolds
import Definitions.hex_41.hex_04.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePKeyEig2
import Definitions.hex_24.hex_62.Def_Formalism_LocalToGlobal_CharacterGerms_RankMaximalSelfUnconditional
import Theorems.hex_37.hex_35.Thm_Formalism_L2_FormalSeriesBounds_FBChart_rawCol_sg
import Theorems.hex_8c.hex_95.Thm_Formalism_L2_FormalSeriesBounds_FBChart_rawSelf_sg
import Theorems.hex_a3.hex_0f.Thm_Formalism_L2_FormalSeriesBounds_FirstUnitSeriesIntegrality_constant_zero_multiplication_triple
import Theorems.hex_c6.hex_51.Thm_Formalism_L2_FormalSeriesBounds_FirstUnitSeriesIntegrality_double_multiplication_integral
import Theorems.hex_af.hex_06.Thm_Formalism_L2_FormalSeriesBounds_FirstUnitSeriesIntegrality_ev_ex
import Theorems.hex_18.hex_0c.Thm_Formalism_L2_FormalSeriesBounds_FirstUnitSeriesIntegrality_ex_add
import Theorems.hex_69.hex_da.Thm_Formalism_L2_FormalSeriesBounds_FirstUnitSeriesIntegrality_ex_sum
import Theorems.hex_fd.hex_10.Thm_Formalism_L2_FormalSeriesBounds_FirstUnitSeriesIntegrality_ex_zero
import Theorems.hex_f4.hex_7e.Thm_Formalism_L2_FormalSeriesBounds_FirstUnitSeriesIntegrality_first_partial_unit_constantCoeff
import Theorems.hex_3b.hex_13.Thm_Formalism_L2_FormalSeriesBounds_FirstUnitSeriesIntegrality_first_partial_unit_integral
import Theorems.hex_ed.hex_14.Thm_Formalism_L2_FormalSeriesBounds_FirstUnitSeriesIntegrality_height_multiple_constantCoeff
import Theorems.hex_9c.hex_8b.Thm_Formalism_L2_FormalSeriesBounds_FirstUnitSeriesIntegrality_intS_of_mul_eq_one
import Theorems.hex_37.hex_a1.Thm_Formalism_L2_FormalSeriesBounds_FirstUnitSeriesIntegrality_mulL_int
import Theorems.hex_f2.hex_7c.Thm_Formalism_L2_FormalSeriesBounds_FirstUnitSeriesIntegrality_multiplication_constantCoeff_zero
import Theorems.hex_0c.hex_2d.Thm_Formalism_L2_FormalSeriesBounds_FirstUnitSeriesIntegrality_sum_height_telescope
import Theorems.hex_06.hex_a4.Thm_Formalism_L2_FormalSeriesBounds_FirstVanishing_Agr_smul
import Theorems.hex_88.hex_75.Thm_Formalism_L2_FormalSeriesBounds_FirstVanishing_coeff_subst_scale
import Theorems.hex_69.hex_d1.Thm_Formalism_L2_FormalSeriesBounds_FirstVanishing_intS_cv
import Theorems.hex_c0.hex_e9.Thm_Formalism_L2_FormalSeriesBounds_FunEq_QQ_frob
import Theorems.hex_25.hex_a1.Thm_Formalism_L2_FormalSeriesBounds_FunEq_QQ_int
import Theorems.hex_91.hex_59.Thm_Formalism_L2_FormalSeriesBounds_FunEq_QQ_one
import Theorems.hex_59.hex_9c.Thm_Formalism_L2_FormalSeriesBounds_FunEq_SS_d
import Theorems.hex_34.hex_f6.Thm_Formalism_L2_FormalSeriesBounds_FunEq_SS_int
import Theorems.hex_98.hex_59.Thm_Formalism_L2_FormalSeriesBounds_FunEq_UU_one
import Theorems.hex_a5.hex_61.Thm_Formalism_L2_FormalSeriesBounds_FunEq_coeff_mul_cong
import Theorems.hex_fe.hex_e4.Thm_Formalism_L2_FormalSeriesBounds_FunEq_constant_zero_restrict_points
import Theorems.hex_62.hex_80.Thm_Formalism_L2_FormalSeriesBounds_FunEq_constant_zero_two_points
import Theorems.hex_08.hex_1e.Thm_Formalism_L2_FormalSeriesBounds_FunEq_d_ev_keep
import Theorems.hex_3c.hex_31.Thm_Formalism_L2_FormalSeriesBounds_FunEq_frobD_mul
import Theorems.hex_eb.hex_d7.Thm_Formalism_L2_FormalSeriesBounds_FunEq_frobX_of
import Theorems.hex_76.hex_b0.Thm_Formalism_L2_FormalSeriesBounds_FunEq_ident
import Theorems.hex_18.hex_79.Thm_Formalism_L2_FormalSeriesBounds_FunEq_int_two
import Theorems.hex_21.hex_7e.Thm_Formalism_L2_FormalSeriesBounds_FunEq_link
import Theorems.hex_a5.hex_59.Thm_Formalism_L2_FormalSeriesBounds_FunEq_phiP
import Theorems.hex_97.hex_8b.Thm_Formalism_L2_FormalSeriesBounds_FunEq_phiQ
import Theorems.hex_58.hex_63.Thm_Formalism_L2_FormalSeriesBounds_FunEq_second_pairing_pow_frobenius
import Theorems.hex_df.hex_57.Thm_Formalism_L2_FormalSeriesBounds_FunEq_second_pairing_pow_restrict_one
import Theorems.hex_d1.hex_fc.Thm_Formalism_L2_FormalSeriesBounds_FunEq_triple_coordinate_integral
import Theorems.hex_f9.hex_82.Thm_Formalism_L2_FormalSeriesBounds_FunEq_triple_point_pderiv_first_zero
import Theorems.hex_e7.hex_4f.Thm_Formalism_L2_FormalSeriesBounds_FunEq_triple_sum_constantCoeff
import Theorems.hex_f3.hex_8e.Thm_Formalism_L2_FormalSeriesBounds_FunEq_z0p3
import Theorems.hex_e5.hex_97.Thm_Formalism_L2_FormalSeriesBounds_GmExArith_mm_add
import Theorems.hex_99.hex_53.Thm_Formalism_L2_FormalSeriesBounds_GmExArith_mm_int_mul
import Theorems.hex_39.hex_af.Thm_Formalism_L2_FormalSeriesBounds_GmExArith_mm_neg
import Theorems.hex_03.hex_3a.Thm_Formalism_L2_FormalSeriesBounds_GmExArith_mm_sub
import Theorems.hex_d5.hex_02.Thm_Formalism_L2_FormalSeriesBounds_GmExArith_mm_sum
import Theorems.hex_86.hex_ba.Thm_Formalism_L2_FormalSeriesBounds_LiftedCoordinateEvaluation_constant_zero_double_multiplication
import Theorems.hex_bc.hex_a1.Thm_Formalism_L2_FormalSeriesBounds_LiftedCoordinateEvaluation_constant_zero_lift_triple
import Theorems.hex_5c.hex_02.Thm_Formalism_L2_FormalSeriesBounds_LiftedCoordinateEvaluation_dE
import Theorems.hex_89.hex_33.Thm_Formalism_L2_FormalSeriesBounds_LiftedCoordinateEvaluation_z0P0
import Theorems.hex_62.hex_ef.Thm_Formalism_L2_FormalSeriesBounds_LogarithmSeriesLinearTerm_coeff1_of_lgLin
import Theorems.hex_70.hex_11.Thm_Formalism_L2_FormalSeriesBounds_LogarithmSeriesLinearTerm_lg0
import Theorems.hex_e2.hex_53.Thm_Formalism_L2_FormalSeriesBounds_MaximalIdealCongruence_MMS_ev_of
import Theorems.hex_99.hex_a1.Thm_Formalism_L2_FormalSeriesBounds_MaximalIdealCongruence_mm_l_mul
import Theorems.hex_e5.hex_69.Thm_Formalism_L2_FormalSeriesBounds_MaximalIdealCongruence_mm_of_natCast_mul
import Theorems.hex_2d.hex_0d.Thm_Formalism_L2_FormalSeriesBounds_MaximalIdealCongruence_mm_sub
import Theorems.hex_a0.hex_06.Thm_Formalism_L2_FormalSeriesBounds_MaximalIdealCongruence_mms_l_mul
import Theorems.hex_bc.hex_c5.Thm_Formalism_L2_FormalSeriesBounds_MulLFrob_JL_int
import Theorems.hex_2f.hex_7a.Thm_Formalism_L2_FormalSeriesBounds_OActSelf_cc_sgP
import Theorems.hex_a0.hex_32.Thm_Formalism_L2_FormalSeriesBounds_PairPointEvaluation_aLin_eq
import Theorems.hex_51.hex_9b.Thm_Formalism_L2_FormalSeriesBounds_PairPointEvaluation_eval_single_comp
import Theorems.hex_06.hex_cc.Thm_Formalism_L2_FormalSeriesBounds_PairPointEvaluation_idx_apply
import Theorems.hex_eb.hex_5d.Thm_Formalism_L2_FormalSeriesBounds_PairPointEvaluation_intS_zl
import Theorems.hex_6e.hex_6e.Thm_Formalism_L2_FormalSeriesBounds_PairPointEvaluation_mulL_comm
import Theorems.hex_91.hex_9d.Thm_Formalism_L2_FormalSeriesBounds_PartialDerivEval_FK_self
import Theorems.hex_28.hex_e1.Thm_Formalism_L2_FormalSeriesBounds_PartialDerivEval_const_ev
import Theorems.hex_c8.hex_29.Thm_Formalism_L2_FormalSeriesBounds_PartialDerivEval_ev_C
import Theorems.hex_1e.hex_f9.Thm_Formalism_L2_FormalSeriesBounds_PartialDerivEval_ev_X
import Theorems.hex_3f.hex_44.Thm_Formalism_L2_FormalSeriesBounds_PartialDerivEval_ev_add
import Theorems.hex_0f.hex_34.Thm_Formalism_L2_FormalSeriesBounds_PartialDerivEval_ev_ev
import Theorems.hex_69.hex_19.Thm_Formalism_L2_FormalSeriesBounds_PartialDerivEval_ev_mul
import Theorems.hex_4c.hex_cf.Thm_Formalism_L2_FormalSeriesBounds_PartialDerivEval_ev_sub
import Theorems.hex_56.hex_26.Thm_Formalism_L2_FormalSeriesBounds_PartialDerivEval_eval_points_two
import Theorems.hex_2a.hex_d3.Thm_Formalism_L2_FormalSeriesBounds_PartialDerivEval_ge_natCast
import Theorems.hex_af.hex_44.Thm_Formalism_L2_FormalSeriesBounds_PartialDerivEval_h_const
import Theorems.hex_5f.hex_a0.Thm_Formalism_L2_FormalSeriesBounds_PartialDerivEval_intS_X
import Theorems.hex_0c.hex_a8.Thm_Formalism_L2_FormalSeriesBounds_PartialDerivEval_intS_add
import Theorems.hex_cd.hex_9f.Thm_Formalism_L2_FormalSeriesBounds_PartialDerivEval_intS_ev
import Theorems.hex_70.hex_df.Thm_Formalism_L2_FormalSeriesBounds_PartialDerivEval_intS_mul
import Theorems.hex_a6.hex_52.Thm_Formalism_L2_FormalSeriesBounds_PartialDerivEval_intS_neg
import Theorems.hex_6f.hex_12.Thm_Formalism_L2_FormalSeriesBounds_PartialDerivEval_intS_one
import Theorems.hex_dd.hex_1c.Thm_Formalism_L2_FormalSeriesBounds_PartialDerivEval_intS_pderiv
import Theorems.hex_f1.hex_09.Thm_Formalism_L2_FormalSeriesBounds_PartialDerivEval_intS_pow
import Theorems.hex_3b.hex_48.Thm_Formalism_L2_FormalSeriesBounds_PartialDerivEval_intS_subst
import Theorems.hex_09.hex_f6.Thm_Formalism_L2_FormalSeriesBounds_PartialDerivEval_intS_sum
import Theorems.hex_7a.hex_31.Thm_Formalism_L2_FormalSeriesBounds_PartialDerivEval_intS_zero
import Theorems.hex_f8.hex_c8.Thm_Formalism_L2_FormalSeriesBounds_PartialDerivEval_pderiv_expS
import Theorems.hex_67.hex_49.Thm_Formalism_L2_FormalSeriesBounds_PartialDerivEval_toK_self
import Theorems.hex_fc.hex_84.Thm_Formalism_L2_FormalSeriesBounds_PartialDerivEval_z0_1
import Theorems.hex_59.hex_fb.Thm_Formalism_L2_FormalSeriesBounds_PartialDerivEval_z0_pp
import Theorems.hex_55.hex_91.Thm_Formalism_L2_FormalSeriesBounds_PartialDerivEval_z0_pt
import Theorems.hex_5e.hex_76.Thm_Formalism_L2_FormalSeriesBounds_RowTiePKey_keyEig_holds
import Theorems.hex_a0.hex_cb.Thm_Formalism_L2_FormalSeriesBounds_RowTiePLSmall_lSmall_holds
import Theorems.hex_e6.hex_19.Thm_Formalism_L2_FormalSeriesBounds_RowTiePProj_pow_cong
import Theorems.hex_f1.hex_b9.Thm_Formalism_L2_FormalSeriesBounds_RowTiePProj_star_rel
import Theorems.hex_f6.hex_b8.Thm_Formalism_L2_FormalSeriesBounds_RowTiePProj_tends_pow_one
import Theorems.hex_fe.hex_47.Thm_Formalism_L2_FormalSeriesBounds_SelfAdjointCongruence_coeff_l_frob
import Theorems.hex_6b.hex_a7.Thm_Formalism_L2_FormalSeriesBounds_SelfAdjointCongruence_coeff_lt_frob
import Theorems.hex_2e.hex_96.Thm_Formalism_L2_FormalSeriesBounds_SelfAdjointCongruence_coeff_one_subst_curve
import Theorems.hex_cb.hex_bd.Thm_Formalism_L2_FormalSeriesBounds_SelfAdjointCongruence_lowMM_subst
import Theorems.hex_0c.hex_fa.Thm_Formalism_L2_FormalSeriesBounds_SelfAdjointTop_aLin_single
import Theorems.hex_32.hex_35.Thm_Formalism_L2_FormalSeriesBounds_SelfAdjointTop_coeff_aOf_smul
import Theorems.hex_18.hex_52.Thm_Formalism_L2_FormalSeriesBounds_SelfAdjointTop_first_vanishing_of_unit_smul
import Theorems.hex_76.hex_91.Thm_Formalism_L2_FormalSeriesBounds_SelfAdjointTop_linAct_comb
import Theorems.hex_20.hex_22.Thm_Formalism_L2_FormalSeriesBounds_SelfAdjointTop_mm_of_unit_mul
import Theorems.hex_bb.hex_bf.Thm_Formalism_L2_FormalSeriesBounds_SelfAdjointTop_not_mm_one
import Theorems.hex_84.hex_82.Thm_Formalism_L2_FormalSeriesBounds_SelfAdjointTop_tyS_coeff_l
import Theorems.hex_ed.hex_03.Thm_Formalism_L2_FormalSeriesBounds_SelfData_gm_int
import Theorems.hex_28.hex_32.Thm_Formalism_L2_FormalSeriesBounds_SelfData_gm_pair
import Theorems.hex_c5.hex_12.Thm_Formalism_L2_FormalSeriesBounds_SelfLinear_aLin_mul_left
import Theorems.hex_fb.hex_70.Thm_Formalism_L2_FormalSeriesBounds_SelfLinear_aLin_mul_right
import Theorems.hex_71.hex_c4.Thm_Formalism_L2_FormalSeriesBounds_SelfLinear_aLin_sum_right
import Theorems.hex_74.hex_56.Thm_Formalism_L2_FormalSeriesBounds_SelfLinear_actCv_const
import Theorems.hex_20.hex_9a.Thm_Formalism_L2_FormalSeriesBounds_SelfLinear_adj_seq
import Theorems.hex_ef.hex_21.Thm_Formalism_L2_FormalSeriesBounds_SelfLinear_gm_frob
import Theorems.hex_4d.hex_72.Thm_Formalism_L2_FormalSeriesBounds_SelfLinear_linAct_int
import Theorems.hex_67.hex_63.Thm_Formalism_L2_FormalSeriesBounds_SelfLinear_linAct_of_lim
import Theorems.hex_70.hex_ce.Thm_Formalism_L2_FormalSeriesBounds_SelfLinear_mm_of_unit_mul
import Theorems.hex_a3.hex_ad.Thm_Formalism_L2_FormalSeriesBounds_VF_Ge_mul_int
import Theorems.hex_45.hex_6b.Thm_Formalism_L2_FormalSeriesBounds_VF_Ge_one
import Theorems.hex_66.hex_df.Thm_Formalism_L2_FormalSeriesBounds_VF_Ge_pow
import Theorems.hex_2c.hex_e5.Thm_Formalism_L2_FormalSeriesBounds_VF_Ge_sum
import Theorems.hex_56.hex_e5.Thm_Formalism_L2_FormalSeriesBounds_VF_Ge_zero
import Theorems.hex_ee.hex_22.Thm_Formalism_L2_FormalSeriesBounds_ZeroAxisEmbedding_Sv_eq
import Theorems.hex_79.hex_db.Thm_Formalism_L2_FormalSeriesBounds_ZeroAxisEmbedding_coeff_l_frob
import Theorems.hex_23.hex_7c.Thm_Formalism_L2_FormalSeriesBounds_ZeroAxisEmbedding_v_one_sub
import Theorems.hex_11.hex_31.Thm_Formalism_L2_FormalSeriesBounds_agr_of_ty
import Theorems.hex_52.hex_7a.Thm_Formalism_L2_FormalSeriesBounds_agr_subst_left
import Theorems.hex_08.hex_87.Thm_Formalism_L2_FormalSeriesBounds_coeff1_of_lgLin
import Theorems.hex_a1.hex_25.Thm_Formalism_L2_FormalSeriesBounds_coeff_zl
import Theorems.hex_72.hex_80.Thm_Formalism_L2_FormalSeriesBounds_constantCoeff_uncurry
import Theorems.hex_11.hex_df.Thm_Formalism_L2_FormalSeriesBounds_constant_zero_first_zero_self
import Theorems.hex_8a.hex_68.Thm_Formalism_L2_FormalSeriesBounds_eval_single_eq_subst
import Theorems.hex_d2.hex_1f.Thm_Formalism_L2_FormalSeriesBounds_first_step_second_half
import Theorems.hex_c4.hex_eb.Thm_Formalism_L2_FormalSeriesBounds_first_vanishing_core
import Theorems.hex_4f.hex_b4.Thm_Formalism_L2_FormalSeriesBounds_hom_of_lgLin
import Theorems.hex_3c.hex_3f.Thm_Formalism_L2_FormalSeriesBounds_intS_aOf
import Theorems.hex_d4.hex_90.Thm_Formalism_L2_FormalSeriesBounds_intS_c2lin
import Theorems.hex_60.hex_bb.Thm_Formalism_L2_FormalSeriesBounds_linear_part_first_unit
import Theorems.hex_bc.hex_be.Thm_Formalism_L2_FormalSeriesBounds_mm_add
import Theorems.hex_a6.hex_b0.Thm_Formalism_L2_FormalSeriesBounds_mm_mul_ge
import Theorems.hex_e1.hex_9b.Thm_Formalism_L2_FormalSeriesBounds_mm_sum
import Theorems.hex_54.hex_1a.Thm_Formalism_L2_FormalSeriesBounds_mm_zero
import Theorems.hex_bb.hex_0f.Thm_Formalism_L2_FormalSeriesBounds_mulLFrob_holds
import Theorems.hex_62.hex_32.Thm_Formalism_L2_FormalSeriesBounds_projLieSelf_of
import Theorems.hex_75.hex_c2.Thm_Formalism_L2_FormalSeriesBounds_subst_inCol
import Theorems.hex_df.hex_c3.Thm_Formalism_L2_FormalSeriesBounds_subst_singlePointUncurry
import Theorems.hex_6e.hex_9a.Thm_P2M_Formalism_L2_FormalSeriesBounds_LogarithmSeriesLinearTerm_ex_lg_at__495c9da45091
import Theorems.hex_35.hex_f7.Thm_P2M_Formalism_L2_FormalSeriesBounds_LogarithmSeriesLinearTerm_lg_mulCv__e74ce7a98ca2
import Theorems.hex_80.hex_3f.Thm_P2M_Formalism_L2_FormalSeriesBounds_MaximalIdealCongruence_mm_mul_ge__92a579d41512
import Theorems.hex_9a.hex_bb.Thm_P2M_Formalism_L2_FormalSeriesBounds_coeffX__1aadf86171d1
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option autoImplicit false

section
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Classical
namespace Formalism.L2.FormalSeriesBounds.FirstUnitSeriesIntegrality
open Formalism.L2.FormalSeriesBounds Formalism.L2.FormalSeriesBounds.PartialDerivEval ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ MvPowerSeries
variable {C : Type} [Field C] [CharZero C]
variable {dd : ℕ}
theorem double_multiplication_succ (G : FGLaw C dd) (n : ℕ) (i : Fin dd) :
    mm2 G (n + 1) i = ev ![mm2 G n, pt C (n := 2) dd 0] (G.F i) := by
  have h1 : Z0 (![pt C (n := 2) dd 0] : Fin 1 → Pt C 2 dd) := fun k j => by fin_cases k; exact z0_pt 0 j
  have h2 : Z0 (![mulL G.F n, pt C dd 0] : Fin 2 → Pt C 1 dd) := fun k j => by
    fin_cases k
    · exact multiplication_constantCoeff_zero G n j
    · exact z0_pt 0 j
  show ev ![pt C (n := 2) dd 0] (ev ![mulL G.F n, pt C dd 0] (G.F i)) = _
  rw [ev_ev h2 h1]
  congr 1
  funext k j
  fin_cases k
  · rfl
  · exact ev_X h1 0 j
end Formalism.L2.FormalSeriesBounds.FirstUnitSeriesIntegrality
end
end
section
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Classical
namespace Formalism.L2.FormalSeriesBounds.FirstUnitSeriesIntegrality
open Formalism.L2.FormalSeriesBounds Formalism.L2.FormalSeriesBounds.PartialDerivEval ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ MvPowerSeries
variable {C : Type} [Field C] [CharZero C]
variable {dd : ℕ}
variable {V : VF C} {O : Type} [CommRing O] [StarRing O]
theorem first_partial_unit_eq_exp (Y : FBChart C V O dd) (n : ℕ) : p1 Y n = ex (gg Y n + Y.h - gg Y (n + 1)) := by
  have hph : Y.B.ph1 = ex (ev (n := 3) ![pt C dd 0, pt C dd 2] Y.h + ev (n := 3) ![pt C dd 1, pt C dd 2] Y.h -
      ev (n := 3) ![addOf Y.B.G.F (pt C dd 0) (pt C dd 1), pt C dd 2] Y.h) := by
    have := Y.gauge.ph1
    rwa [toK_self, FK_self] at this
  have h3 := constant_zero_multiplication_triple Y n
  have hA : Z0 (![pt C (n := 3) dd 0, pt C dd 2] : Fin 2 → Pt C 3 dd) := fun k j => by
    fin_cases k
    · exact z0_pt 0 j
    · exact z0_pt 2 j
  have hB : Z0 (![pt C (n := 3) dd 1, pt C dd 2] : Fin 2 → Pt C 3 dd) := fun k j => by
    fin_cases k
    · exact z0_pt 1 j
    · exact z0_pt 2 j
  have hPP : Z0 (![pt C (n := 3) dd 0, pt C dd 1] : Fin 2 → Pt C 3 dd) := fun k j => by
    fin_cases k
    · exact z0_pt 0 j
    · exact z0_pt 1 j
  have hadd : ∀ j, constantCoeff (addOf Y.B.G.F (pt C (n := 3) dd 0) (pt C dd 1) j) = 0 := fun j =>
    const_ev hPP (Y.B.G.const j)
  have hC : Z0 (![addOf Y.B.G.F (pt C (n := 3) dd 0) (pt C dd 1), pt C dd 2] : Fin 2 → Pt C 3 dd) := fun k j => by
    fin_cases k
    · exact hadd j
    · exact z0_pt 2 j
  have hE0 : constantCoeff (ev (n := 3) ![pt C dd 0, pt C dd 2] Y.h + ev (n := 3) ![pt C dd 1, pt C dd 2] Y.h -
      ev (n := 3) ![addOf Y.B.G.F (pt C dd 0) (pt C dd 1), pt C dd 2] Y.h) = 0 := by
    rw [map_sub, map_add, const_ev hA (h_const Y), const_ev hB (h_const Y), const_ev hC (h_const Y)]
    simp
  unfold p1
  rw [hph, ev_ex h3 _ hE0, ev_sub h3, ev_add h3, ev_ev hA h3, ev_ev hB h3, ev_ev hC h3]
  congr 1
  have eA : (fun k i => ev ![mm2 Y.B.G n, pt C (n := 2) dd 0, pt C (n := 2) dd 1]
      ((![pt C (n := 3) dd 0, pt C dd 2] : Fin 2 → Pt C 3 dd) k i)) = ![mm2 Y.B.G n, pt C (n := 2) dd 1] := by
    funext k i
    fin_cases k
    · exact ev_X h3 0 i
    · exact ev_X h3 2 i
  have eB : (fun k i => ev ![mm2 Y.B.G n, pt C (n := 2) dd 0, pt C (n := 2) dd 1]
      ((![pt C (n := 3) dd 1, pt C dd 2] : Fin 2 → Pt C 3 dd) k i)) = ![pt C (n := 2) dd 0, pt C (n := 2) dd 1] := by
    funext k i
    fin_cases k
    · exact ev_X h3 1 i
    · exact ev_X h3 2 i
  have eC : (fun k i => ev ![mm2 Y.B.G n, pt C (n := 2) dd 0, pt C (n := 2) dd 1]
      ((![addOf Y.B.G.F (pt C (n := 3) dd 0) (pt C dd 1), pt C dd 2] : Fin 2 → Pt C 3 dd) k i)) =
      ![mm2 Y.B.G (n + 1), pt C (n := 2) dd 1] := by
    funext k i
    fin_cases k
    · show ev ![mm2 Y.B.G n, pt C (n := 2) dd 0, pt C (n := 2) dd 1]
          (ev ![pt C (n := 3) dd 0, pt C dd 1] (Y.B.G.F i)) = mm2 Y.B.G (n + 1) i
      rw [ev_ev hPP h3, double_multiplication_succ]
      congr 1
      funext k' j
      fin_cases k'
      · exact ev_X h3 0 j
      · exact ev_X h3 1 j
    · exact ev_X h3 2 i
  rw [eA, eB, eC, PartialDerivEval.eval_points_two]
  rfl
end Formalism.L2.FormalSeriesBounds.FirstUnitSeriesIntegrality
end
end
section
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Classical
namespace Formalism.L2.FormalSeriesBounds.FirstUnitSeriesIntegrality
open Formalism.L2.FormalSeriesBounds Formalism.L2.FormalSeriesBounds.PartialDerivEval ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ MvPowerSeries
variable {C : Type} [Field C] [CharZero C]
variable {dd : ℕ}
variable {V : VF C} {O : Type} [CommRing O] [StarRing O]
theorem second_coord_mul_inner (Y : FBChart C V O dd) : Y.u1 * ∏ i ∈ Finset.range (V.l - 1), p1 Y (i + 1) = 1 := by
  have hl : 1 ≤ V.l := V.l_prime.one_lt.le
  have hu : Y.u1 = ex (gg Y V.l - (V.l : C) • Y.h) := rfl
  have hE : ∀ i, constantCoeff (gg Y (i + 1) + Y.h - gg Y (i + 1 + 1)) = 0 := fun i => by
    rw [map_sub, map_add, height_multiple_constantCoeff, height_multiple_constantCoeff, h_const]; simp
  have hprod : ∏ i ∈ Finset.range (V.l - 1), p1 Y (i + 1) =
      ex (∑ i ∈ Finset.range (V.l - 1), (gg Y (i + 1) + Y.h - gg Y (i + 1 + 1))) := by
    rw [ex_sum _ _ hE]
    exact Finset.prod_congr rfl fun i _ => first_partial_unit_eq_exp Y (i + 1)
  have hU0 : constantCoeff (gg Y V.l - (V.l : C) • Y.h) = 0 := by
    rw [map_sub, height_multiple_constantCoeff, show (V.l : C) • Y.h = ((V.l : ℕ) : PS C 2 dd) * Y.h by
      rw [Nat.cast_smul_eq_nsmul, nsmul_eq_mul], map_mul, h_const, mul_zero, sub_zero]
  have hS0 : constantCoeff (∑ i ∈ Finset.range (V.l - 1), (gg Y (i + 1) + Y.h - gg Y (i + 1 + 1))) = 0 := by
    rw [map_sum]; exact Finset.sum_eq_zero fun i _ => hE i
  rw [hu, hprod, ← ex_add _ _ hU0 hS0, sum_height_telescope Y V.l hl]
  have key : ∀ (A B : PS C 2 dd) (L : ℕ), 1 ≤ L → A - L • B + (B - A + (L - 1) • B) = 0 := by
    intro A B L hL
    obtain ⟨n, rfl⟩ : ∃ n, L = n + 1 := ⟨L - 1, by omega⟩
    rw [Nat.add_sub_cancel, succ_nsmul]
    abel
  have e : gg Y V.l - (V.l : C) • Y.h + (Y.h - gg Y V.l + (V.l - 1) • Y.h) = 0 := by
    rw [Nat.cast_smul_eq_nsmul C]
    exact key _ _ _ hl
  rw [e, ex_zero]
end Formalism.L2.FormalSeriesBounds.FirstUnitSeriesIntegrality
end
end
section
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Classical
namespace Formalism.L2.FormalSeriesBounds
open FirstUnitSeriesIntegrality
theorem first_unit_series_integral : FirstUnitSeriesIntegral := by
  intro C _ _ V O _ _ dd Y
  have hP : IntS V (∏ i ∈ Finset.range (V.l - 1), p1 Y (i + 1)) :=
    Finset.prod_induction _ (IntS V) (fun a b ha hb => PartialDerivEval.intS_mul ha hb) PartialDerivEval.intS_one
      fun i _ => first_partial_unit_integral Y (i + 1)
  have hP0 : MvPowerSeries.constantCoeff (∏ i ∈ Finset.range (V.l - 1), p1 Y (i + 1)) = 1 := by
    rw [map_prod]; exact Finset.prod_eq_one fun i _ => first_partial_unit_constantCoeff Y (i + 1)
  exact intS_of_mul_eq_one (by rw [mul_comm]; exact second_coord_mul_inner Y) hP0 hP
end Formalism.L2.FormalSeriesBounds
end
end
section
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Classical
namespace Formalism.L2.FormalSeriesBounds
open LiftedCoordinateEvaluation MvPowerSeries ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ
theorem first_unit_series_frobenius : FirstUnitSeriesFrobenius := by
  intro C _ _ V O _ _ dd Y μ hμ
  obtain ⟨i, hi⟩ := hμ
  have hu : Y.u1 = FB.expS C (evl Y V.l Y.h - (V.l : C) • Y.h) := rfl
  have hE0 : constantCoeff (evl Y V.l Y.h - (V.l : C) • Y.h) = 0 := by
    rw [map_sub, show (V.l : C) • Y.h = ((V.l : ℕ) : PS C 2 dd) * Y.h by
      rw [Nat.cast_smul_eq_nsmul, nsmul_eq_mul], map_mul, PartialDerivEval.h_const, mul_zero, sub_zero]
    exact FirstUnitSeriesIntegrality.height_multiple_constantCoeff Y V.l
  have hd : pderiv C ((0 : Fin 2), i) Y.u1 =
      (V.l : PS C 2 dd) * (Y.u1 * ∑ m, (Pm Y m - evl Y V.l (Pm Y m)) * logJacobianTwoPoints Y m i) := by
    rw [hu, PartialDerivEval.pderiv_expS hE0, dE, ← hu]; ring
  have hint : IntS V (Y.u1 * ∑ m, (Pm Y m - evl Y V.l (Pm Y m)) * logJacobianTwoPoints Y m i) := by
    refine PartialDerivEval.intS_mul (first_unit_series_integral C V O dd Y)
      (PartialDerivEval.intS_sum _ fun m _ => PartialDerivEval.intS_mul ?_ ?_)
    · have hP : IntS V (Pm Y m) := by
        refine PartialDerivEval.intS_ev constant_zero_lift_triple (fun k j => ?_) (PartialDerivEval.intS_pderiv Y.intPh1 _)
        fin_cases k
        · exact PartialDerivEval.intS_X _
        · exact PartialDerivEval.intS_zero
        · exact PartialDerivEval.intS_X _
      have hP' : IntS V (evl Y V.l (Pm Y m)) := by
        refine PartialDerivEval.intS_ev (constant_zero_double_multiplication Y V.l) (fun k j => ?_) hP
        fin_cases k
        · exact FirstUnitSeriesIntegrality.double_multiplication_integral Y.B.G Y.intF V.l j
        · exact PartialDerivEval.intS_X _
      rw [sub_eq_add_neg]
      exact PartialDerivEval.intS_add hP (PartialDerivEval.intS_neg hP')
    · refine PartialDerivEval.intS_ev (PartialDerivEval.z0_1 _ z0P0) (fun k j => ?_) (MulLFrob.JL_int Y m i)
      fin_cases k
      exact PartialDerivEval.intS_X _
  have hmms : MaximalIdealCongruence.MMS V (pderiv C ((0 : Fin 2), i) Y.u1) := by
    rw [hd]; exact MaximalIdealCongruence.mms_l_mul hint
  have hm0 : μ ((0 : Fin 2), i) ≠ 0 := fun h => hi (h ▸ dvd_zero _)
  set ν := μ - Finsupp.single ((0 : Fin 2), i) 1 with hν
  have hνμ : ν + Finsupp.single ((0 : Fin 2), i) 1 = μ := by
    rw [hν]; refine tsub_add_cancel_of_le ?_
    rw [Finsupp.single_le_iff]; omega
  have hνi : ν ((0 : Fin 2), i) + 1 = μ ((0 : Fin 2), i) := by
    rw [← hνμ, Finsupp.add_apply, Finsupp.single_eq_same]
  have hc := hmms ν
  rw [coeff_pderiv, hνμ] at hc
  have hmC : ((ν ((0 : Fin 2), i) : C) + 1) = ((μ ((0 : Fin 2), i) : ℕ) : C) := by
    rw [← hνi]; push_cast; ring
  rw [hmC, mul_comm] at hc
  exact MaximalIdealCongruence.mm_of_natCast_mul hi (first_unit_series_integral C V O dd Y μ) hc
end Formalism.L2.FormalSeriesBounds
end
end
section
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Classical
namespace Formalism.L2.FormalSeriesBounds
namespace PairPointEvaluation
open ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ PartialDerivEval MaximalIdealCongruence FirstVanishing SelfAdjointCongruence MvPowerSeries
variable {C : Type} [Field C] [CharZero C] {V : VF C} {O : Type} [CommRing O] [StarRing O] {dd : ℕ}
theorem linear_part_unit_frobenius (Y : FBChart C V O dd) {w : Fin dd → C} (hw : ∀ i, V.Ge 0 (w i)) : FrobX V (zl w Y.u1) := by
  intro μ hμ
  obtain ⟨i, hi⟩ := hμ
  rw [coeff_zl]
  refine mm_sum _ _ fun j _ => mm_mul_ge' (hw j) (first_unit_series_frobenius C V O dd Y _ ⟨i, ?_⟩)
  rw [idx_apply]
  exact hi
end PairPointEvaluation
end Formalism.L2.FormalSeriesBounds
end
end
section
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Classical
namespace Formalism.L2.FormalSeriesBounds
open ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ PartialDerivEval MaximalIdealCongruence FirstVanishing SelfAdjointCongruence PairPointEvaluation MvPowerSeries
theorem aLinAdj_holds : ALinAdjSt := by
  intro C _ _ V O _ _ dd Y e eb heI hebI he0 heb0 hhom hW u hu hV1 v hv
  have hl := V.l_prime.two_le
  obtain ⟨M, hMdef⟩ : ∃ M : Pt C 1 dd, M = mulL Y.B.G.F V.l := ⟨_, rfl⟩
  have hM0 : ∀ j, constantCoeff (M j) = 0 := fun j => by rw [hMdef]; exact FirstUnitSeriesIntegrality.multiplication_constantCoeff_zero Y.B.G V.l j
  have hMI : ∀ j, IntS V (M j) := fun j => by rw [hMdef]; exact FirstUnitSeriesIntegrality.mulL_int Y.B.G Y.intF V.l j
  have hMF : ∀ k, FrobX V (M k) := fun k μ hμ => by rw [hMdef]; exact mulLFrob_holds C V O dd Y k μ hμ
  obtain ⟨v', hv'def⟩ : ∃ v' : Fin dd → C, v' = linAct eb v := ⟨_, rfl⟩
  have hv' : ∀ i, V.Ge 0 (v' i) := fun i => by
    rw [hv'def]
    exact VF.Ge.sum fun j _ => VF.Ge.mul_int (hebI i _) (hv j)
  obtain ⟨T, hTdef⟩ : ∃ T : PS C 1 dd, T = zl v (FB.expS C (ev (n := 2) ![comp1 e (pt C dd 0), pt C dd 1] Y.h -
      ev (n := 2) ![pt C dd 0, comp1 eb (pt C dd 1)] Y.h)) := ⟨_, rfl⟩
  have hS : ∀ w, zl w Y.u1 = MvPowerSeries.C (V.l : C) * Y.sgP w - ev (n := 1) ![M] (Y.sgP w) := fun w => by
    rw [linear_part_first_unit, hMdef, MvPowerSeries.smul_eq_C_mul]
  have hT : T = Y.sgP v' - ev (n := 1) ![e] (Y.sgP v) := by
    rw [hTdef, constant_zero_first_zero_self Y e eb he0 heb0 v, hv'def]
  have hTI : IntS V T := by rw [hTdef]; exact intS_zl hv hW
  have hsg0 : ∀ w, constantCoeff (Y.sgP w) = 0 := fun w => OActSelf.cc_sgP Y w
  have hT0 : constantCoeff T = 0 := by
    rw [hT, map_sub, hsg0, const_ev (z0_1 e he0) (hsg0 v), sub_zero]
  have hS0 : ∀ w, constantCoeff (zl w Y.u1) = 0 := fun w => by
    rw [hS, map_sub, map_mul, hsg0, const_ev (z0_1 M hM0) (hsg0 w), mul_zero, sub_zero]
  have hSI : ∀ w, (∀ i, V.Ge 0 (w i)) → IntS V (zl w Y.u1) := fun w hw => intS_zl hw (first_unit_series_integral C V O dd Y)

  have key : ev (n := 1) ![e] (zl v Y.u1) + MvPowerSeries.C (V.l : C) * T = zl v' Y.u1 + ev (n := 1) ![M] T := by
    rw [hS, hS, hT, ev_sub (z0_1 e he0), ev_mul (z0_1 e he0), ev_C, ev_sub (z0_1 M hM0), eval_single_comp he0 hM0,
      eval_single_comp hM0 he0, hMdef, mulL_comm Y.B.G he0 hhom]
    ring

  obtain ⟨γ0, hγ0def⟩ : ∃ γ0 : Fin dd → PowerSeries C, γ0 = fun i => u i • (MvPowerSeries.X () : PowerSeries C) :=
    ⟨_, rfl⟩
  have hc : ∀ i n, PowerSeries.coeff n (γ0 i) = if n = 1 then u i else 0 := fun i n => by
    rw [hγ0def]
    show PowerSeries.coeff n (u i • (MvPowerSeries.X () : PowerSeries C)) = _
    rw [map_smul, coeffX', smul_eq_mul]
    split_ifs <;> simp
  have hcv0 : IsCv V γ0 := fun i => ⟨by
      have := hc i 0
      rw [if_neg (by omega)] at this
      rwa [PowerSeries.coeff_zero_eq_constantCoeff_apply] at this, fun n => by
      rw [hc]
      split_ifs
      · exact hu i
      · exact VF.Ge.zero 0⟩
  have hγz : ∀ j, constantCoeff (γ0 j) = 0 := fun j => (hcv0 j).1
  have hγI : ∀ j, IntS V (γ0 j) := fun j => intS_cv (hcv0 j).2
  have hG : HasSubst (fun q : Fin 1 × Fin dd => γ0 q.2) := hasSubst_of_constantCoeff_zero fun q => hγz q.2
  have hδ0 : ∀ φ : Pt C 1 dd, (∀ j, constantCoeff (φ j) = 0) →
      ∀ k, constantCoeff (subst (fun q : Fin 1 × Fin dd => γ0 q.2) (φ k)) = 0 :=
    fun φ hφ k => constantCoeff_subst_eq_zero hG (fun q => hγz q.2) (hφ k)
  have hδI : ∀ φ : Pt C 1 dd, (∀ j, IntS V (φ j)) →
      ∀ k, IntS V (subst (fun q : Fin 1 × Fin dd => γ0 q.2) (φ k)) :=
    fun φ hφ k => intS_subst (a := fun q : Fin 1 × Fin dd => γ0 q.2) (fun q => hγz q.2) (fun q => hγI q.2) (hφ k)
  have hδcv : ∀ φ : Pt C 1 dd, (∀ j, constantCoeff (φ j) = 0) → (∀ j, IntS V (φ j)) →
      IsCv V (fun k => subst (fun q : Fin 1 × Fin dd => γ0 q.2) (φ k)) :=
    fun φ h0 hI k => ⟨hδ0 φ h0 k, fun n => hδI φ hI k (Finsupp.single () n)⟩
  have hcomp : ∀ φ : Pt C 1 dd, (∀ j, constantCoeff (φ j) = 0) → ∀ f : PS C 1 dd,
      subst (fun q : Fin 1 × Fin dd => γ0 q.2) (ev (n := 1) ![φ] f) =
        subst (fun q : Fin 1 × Fin dd => subst (fun q : Fin 1 × Fin dd => γ0 q.2) (φ q.2)) f := by
    intro φ hφ f
    have hφS : HasSubst (fun q : Fin 1 × Fin dd => φ q.2) := hasSubst_of_constantCoeff_zero fun q => hφ q.2
    rw [eval_single_eq_subst, subst_comp_subst_apply hφS hG]
  have k2 := congrArg (subst (fun q : Fin 1 × Fin dd => γ0 q.2)) key
  rw [subst_add hG, subst_add hG, ← MvPowerSeries.smul_eq_C_mul, subst_smul hG, hcomp e he0, hcomp M hM0] at k2
  have k3 := congrArg (PowerSeries.coeff V.l) k2
  rw [map_add, map_add, map_smul, smul_eq_mul] at k3

  have hA1 := coeff_l_frob (hSI v hv) (hS0 v) (linear_part_unit_frobenius Y hv) (hδcv e he0 heI)
  have hlin : ∀ i, PowerSeries.coeff 1 (subst (fun q : Fin 1 × Fin dd => γ0 q.2) (e i)) = linAct e u i := fun i => by
    rw [coeff_one_subst_curve (he0 i) hγz]
    unfold linAct
    exact Finset.sum_congr rfl fun j _ => by rw [hc, if_pos rfl]
  simp only [hlin] at hA1
  rw [← aLin_eq] at hA1
  have hA3 := coeff_l_frob (hSI v' hv') (hS0 v') (linear_part_unit_frobenius Y hv') hcv0
  simp only [hc, if_pos] at hA3
  rw [← aLin_eq] at hA3
  have hA2 : V.MM ((V.l : C) * PowerSeries.coeff V.l (subst (fun q : Fin 1 × Fin dd => γ0 q.2) T)) :=
    mm_l_mul (intS_subst (a := fun q : Fin 1 × Fin dd => γ0 q.2) (fun q => hγz q.2) (fun q => hγI q.2) hTI
      (Finsupp.single () V.l))
  have hLow : ∀ k, LowMM V (subst (fun q : Fin 1 × Fin dd => γ0 q.2) (M k)) := by
    intro k n hn
    rcases Nat.lt_or_ge n V.l with h | h
    · exact coeff_lt_frob (hM0 k) (hMF k) hcv0 n h
    · have hnl : n = V.l := le_antisymm hn h
      subst hnl
      have h1 := coeff_l_frob (hMI k) (hM0 k) (hMF k) hcv0
      simp only [hc, if_pos] at h1
      have h2 := hV1 k
      rw [← hMdef] at h2
      have h3 := mm_add h1 h2
      rwa [sub_add_cancel] at h3
  have hA4 : V.MM (PowerSeries.coeff V.l
      (subst (fun q : Fin 1 × Fin dd => subst (fun q : Fin 1 × Fin dd => γ0 q.2) (M q.2)) T)) :=
    lowMM_subst (a := fun q : Fin 1 × Fin dd => subst (fun q : Fin 1 × Fin dd => γ0 q.2) (M q.2))
      (fun q => hδ0 M hM0 q.2) (fun q => hδI M hMI q.2) (fun q => hLow q.2) hTI hT0 V.l le_rfl
  rw [← hv'def]
  obtain ⟨A1, hA1d⟩ : ∃ A1, A1 = PowerSeries.coeff V.l
    (subst (fun q : Fin 1 × Fin dd => subst (fun q : Fin 1 × Fin dd => γ0 q.2) (e q.2)) (zl v Y.u1)) := ⟨_, rfl⟩
  obtain ⟨A3, hA3d⟩ : ∃ A3, A3 = PowerSeries.coeff V.l (subst (fun q : Fin 1 × Fin dd => γ0 q.2) (zl v' Y.u1)) :=
    ⟨_, rfl⟩
  rw [← hA1d, ← hA3d] at k3
  rw [← hA1d] at hA1
  rw [← hA3d] at hA3
  have efin : Y.aLin (linAct e u) v - Y.aLin u v' =
      (A3 - Y.aLin u v') - (A1 - Y.aLin (linAct e u) v) + (A1 - A3) := by ring
  have e13 : A1 - A3 = PowerSeries.coeff V.l
      (subst (fun q : Fin 1 × Fin dd => subst (fun q : Fin 1 × Fin dd => γ0 q.2) (M q.2)) T) -
        (V.l : C) * PowerSeries.coeff V.l (subst (fun q : Fin 1 × Fin dd => γ0 q.2) T) := by
    linear_combination k3
  rw [efin, e13]
  exact mm_add (mm_sub hA3 hA1) (mm_sub hA4 hA2)
end Formalism.L2.FormalSeriesBounds
end
end
section
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Classical
namespace Formalism.L2.FormalSeriesBounds
namespace ZeroAxisEmbedding
open ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ PartialDerivEval MaximalIdealCongruence
variable {C : Type} [Field C] [CharZero C] {V : VF C} {O : Type} [CommRing O] [StarRing O] {dd : ℕ}
end ZeroAxisEmbedding
end Formalism.L2.FormalSeriesBounds
end
end
section
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Classical
namespace Formalism.L2.FormalSeriesBounds
namespace ZeroAxisEmbedding
open ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ PartialDerivEval MaximalIdealCongruence
variable {C : Type} [Field C] [CharZero C] {V : VF C} {O : Type} [CommRing O] [StarRing O] {dd : ℕ}
theorem curve_coefficient_linear_term (Y : FBChart C V O dd) {γ : Fin dd → PowerSeries C} (hγ : IsCv V γ) {U : Fin dd → C}
    (hL : Y.LgLin γ U) (v : Fin dd → C) (hv : ∀ i, V.Ge 0 (v i)) :
    V.MM ((V.l : C) * PowerSeries.coeff V.l (alongCv γ (un1 (Y.sgP v))) - Y.aLin U v) := by
  have hl := V.l_prime.two_le
  have hγ0 : ∀ j, PowerSeries.constantCoeff (γ j) = 0 := fun j => (hγ j).1
  have hγ0' : ∀ j, MvPowerSeries.constantCoeff (γ j) = 0 := hγ0
  have hγI : ∀ j, IntS V (γ j) := fun j => FirstVanishing.intS_cv (hγ j).2
  have hG : MvPowerSeries.HasSubst (fun q : Fin 1 × Fin dd => γ q.2) :=
    MvPowerSeries.hasSubst_of_constantCoeff_zero fun q => hγ0 q.2
  have hu1 := first_unit_series_integral C V O dd Y

  have hSI : IntS V (Sv Y v) := fun μ => by
    show V.Ge 0 (∑ j, v j * MvPowerSeries.coeff (io0 μ + Finsupp.single ((1 : Fin 2), j) 1) Y.u1)
    exact VF.Ge.sum fun j _ => (hv j).mul_int (hu1 _)
  have hSF : ∀ μ : Fin 1 × Fin dd →₀ ℕ, (∃ i, ¬ V.l ∣ μ ((0 : Fin 1), i)) →
      V.MM (MvPowerSeries.coeff μ (Sv Y v)) := by
    rintro μ ⟨i, hi⟩
    show V.MM (∑ j, v j * MvPowerSeries.coeff (io0 μ + Finsupp.single ((1 : Fin 2), j) 1) Y.u1)
    refine mm_sum _ _ fun j _ => mm_mul_ge' (hv j) (first_unit_series_frobenius C V O dd Y _ ⟨i, ?_⟩)
    rw [Finsupp.add_apply, Finsupp.single_apply, if_neg (by simp), add_zero]
    unfold io0
    rw [show ((0 : Fin 2), i) = (fun q : Fin 1 × Fin dd => ((0 : Fin 2), q.2)) ((0 : Fin 1), i) from rfl,
      Finsupp.mapDomain_apply zero_axis_embedding_injective]
    exact hi

  have hA := coeff_l_frob (Sv Y v) hSI hSF hγ
  simp only [LogarithmSeriesLinearTerm.coeff1_of_lgLin Y hγ hL] at hA
  have haL : Y.aLin U v = ∑ i, MvPowerSeries.coeff (Finsupp.single ((0 : Fin 1), i) V.l) (Sv Y v) * U i ^ V.l := by
    have e1 : ∀ j, MvPowerSeries.coeff (Finsupp.single ((0 : Fin 1), j) 1) (Y.aOf U) =
        ∑ i, U i ^ V.l * MvPowerSeries.coeff (Finsupp.single ((0 : Fin 2), i) V.l + Finsupp.single ((1 : Fin 2), j) 1)
          Y.u1 := fun j => by
      show ∑ i, U i ^ V.l * MvPowerSeries.coeff (Finsupp.single ((0 : Fin 2), i) V.l +
        (Finsupp.single ((0 : Fin 1), j) 1).mapDomain (fun q : Fin 1 × Fin dd => ((1 : Fin 2), q.2))) Y.u1 = _
      rw [Finsupp.mapDomain_single]
    have e2 : ∀ i, MvPowerSeries.coeff (Finsupp.single ((0 : Fin 1), i) V.l) (Sv Y v) =
        ∑ j, v j * MvPowerSeries.coeff (Finsupp.single ((0 : Fin 2), i) V.l + Finsupp.single ((1 : Fin 2), j) 1)
          Y.u1 := fun i => by
      show ∑ j, v j * MvPowerSeries.coeff (io0 (Finsupp.single ((0 : Fin 1), i) V.l) +
        Finsupp.single ((1 : Fin 2), j) 1) Y.u1 = _
      unfold io0
      rw [Finsupp.mapDomain_single]
    unfold FBChart.aLin
    simp only [e1, e2, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rw [← haL] at hA

  set s := PowerSeries.coeff V.l (alongCv γ (un1 (Y.sgP v))) with hs
  have hLγ0 : ∀ k, MvPowerSeries.constantCoeff
      (MvPowerSeries.subst (fun q : Fin 1 × Fin dd => γ q.2) (mulL Y.B.G.F V.l k)) = 0 :=
    fun k => MvPowerSeries.constantCoeff_subst_eq_zero hG (fun q => hγ0 q.2) (FirstUnitSeriesIntegrality.multiplication_constantCoeff_zero Y.B.G V.l k)
  have hM : MvPowerSeries.HasSubst (fun q : Fin 1 × Fin dd => mulL Y.B.G.F V.l q.2) :=
    MvPowerSeries.hasSubst_of_constantCoeff_zero fun q => FirstUnitSeriesIntegrality.multiplication_constantCoeff_zero Y.B.G V.l q.2
  have hSg : MvPowerSeries.subst (fun q : Fin 1 × Fin dd => γ q.2) (Sv Y v) =
      (V.l : C) • alongCv γ (un1 (Y.sgP v)) -
        alongCv (fun k => MvPowerSeries.subst (fun q : Fin 1 × Fin dd => γ q.2) (mulL Y.B.G.F V.l k))
          (un1 (Y.sgP v)) := by
    rw [Sv_eq, MvPowerSeries.subst_sub hG, MvPowerSeries.subst_smul hG, eval_single_eq_subst,
      MvPowerSeries.subst_comp_subst_apply hM hG]
    unfold alongCv
    rw [subst_singlePointUncurry hγ0, subst_singlePointUncurry hLγ0]

  have hX0 : ∀ (a : C), MvPowerSeries.constantCoeff (a • (MvPowerSeries.X () : PowerSeries C)) = 0 := by
    intro a
    rw [MvPowerSeries.smul_eq_C_mul, map_mul, MvPowerSeries.constantCoeff_X, mul_zero]
  have hcl : ∀ j, MvPowerSeries.constantCoeff (alongCv γ (un1 (Y.lg j))) = 0 := fun j =>
    MvPowerSeries.constantCoeff_subst_eq_zero (MvPowerSeries.hasSubst_of_constantCoeff_zero hγ0) hγ0 (LogarithmSeriesLinearTerm.lg0 Y j)
  have hclL : ∀ j, MvPowerSeries.constantCoeff ((V.l : C) • alongCv γ (un1 (Y.lg j))) = 0 := fun j => by
    rw [MvPowerSeries.smul_eq_C_mul, map_mul, hcl j, mul_zero]
  have hE : MvPowerSeries.HasSubst (fun k => un1 (Y.ex k)) :=
    MvPowerSeries.hasSubst_of_constantCoeff_zero fun k => by rw [constantCoeff_uncurry, Y.ex_const]
  set Φ := MvPowerSeries.subst (fun k => un1 (Y.ex k)) (un1 (Y.sgP v)) with hΦ
  have eLγ : (fun k => MvPowerSeries.subst (fun q : Fin 1 × Fin dd => γ q.2) (mulL Y.B.G.F V.l k)) =
      fun k => MvPowerSeries.subst (fun j => (V.l : C) • alongCv γ (un1 (Y.lg j))) (un1 (Y.ex k)) := by
    funext k
    rw [← LogarithmSeriesLinearTerm.ex_lg_at' Y _ hLγ0 k]
    simp only [LogarithmSeriesLinearTerm.lg_mulCv' Y hγ0 V.l]
  have eγ : γ = fun k => MvPowerSeries.subst (fun j => alongCv γ (un1 (Y.lg j))) (un1 (Y.ex k)) := by
    funext k
    exact (LogarithmSeriesLinearTerm.ex_lg_at' Y γ hγ0 k).symm
  have h1 : alongCv (fun k => MvPowerSeries.subst (fun q : Fin 1 × Fin dd => γ q.2) (mulL Y.B.G.F V.l k))
      (un1 (Y.sgP v)) = MvPowerSeries.subst (fun j => (V.l : C) • alongCv γ (un1 (Y.lg j))) Φ := by
    rw [eLγ, hΦ, MvPowerSeries.subst_comp_subst_apply hE (MvPowerSeries.hasSubst_of_constantCoeff_zero hclL)]
    rfl
  have h2 : alongCv γ (un1 (Y.sgP v)) = MvPowerSeries.subst (fun j => alongCv γ (un1 (Y.lg j))) Φ := by
    conv_lhs => rw [eγ]
    rw [hΦ, MvPowerSeries.subst_comp_subst_apply hE (MvPowerSeries.hasSubst_of_constantCoeff_zero hcl)]
    rfl
  have hdeg : (Finsupp.single () V.l).degree < V.l ^ 2 := by
    rw [Finsupp.degree_single]
    nlinarith
  have a1 := agr_subst_left (a := fun j => (V.l : C) • alongCv γ (un1 (Y.lg j)))
    (b := fun j => ((V.l : C) * U j) • (MvPowerSeries.X () : PowerSeries C)) hclL (fun j => hX0 _)
    (fun j => by
      have := FirstVanishing.Agr.smul (hL j) (V.l : C)
      rwa [smul_smul] at this) Φ _ hdeg
  have a2 := agr_subst_left (a := fun j => alongCv γ (un1 (Y.lg j)))
    (b := fun j => U j • (MvPowerSeries.X () : PowerSeries C)) hcl (fun j => hX0 _) (fun j => hL j) Φ _ hdeg
  change PowerSeries.coeff V.l _ = PowerSeries.coeff V.l _ at a1 a2
  have hσl : PowerSeries.coeff V.l (alongCv (fun k => MvPowerSeries.subst (fun q : Fin 1 × Fin dd => γ q.2)
      (mulL Y.B.G.F V.l k)) (un1 (Y.sgP v))) = (V.l : C) ^ V.l * s := by
    rw [h1, a1, FirstVanishing.coeff_subst_scale, ← a2, ← h2]

  have hT : PowerSeries.coeff V.l (MvPowerSeries.subst (fun q : Fin 1 × Fin dd => γ q.2) (Sv Y v)) =
      (V.l : C) * s - (V.l : C) ^ V.l * s := by
    rw [hSg, map_sub, map_smul, hσl, smul_eq_mul]
  have hTI' : IntS V (MvPowerSeries.subst (fun q : Fin 1 × Fin dd => γ q.2) (Sv Y v)) :=
    intS_subst (a := fun q : Fin 1 × Fin dd => γ q.2) (fun q => hγ0' q.2) (fun q => hγI q.2) hSI
  have hTI : V.Ge 0 (PowerSeries.coeff V.l (MvPowerSeries.subst (fun q : Fin 1 × Fin dd => γ q.2) (Sv Y v))) :=
    hTI' (Finsupp.single () V.l)
  rw [hT] at hA hTI
  obtain ⟨m, hm⟩ : ∃ m, V.l = m + 2 := ⟨V.l - 2, by omega⟩
  have hmm : V.MM ((V.l : C) ^ (m + 1)) := by
    rw [pow_succ']
    exact mm_l_mul (VF.Ge.pow (ge_natCast V.l) m)
  have hv1 := v_one_sub hmm
  have hne : (1 - (V.l : C) ^ (m + 1)) ≠ 0 := by
    intro h0
    rw [h0, AddValuation.map_zero] at hv1
    exact WithTop.top_ne_zero hv1
  have els : (V.l : C) * s = ((V.l : C) * s - (V.l : C) ^ V.l * s) * (1 - (V.l : C) ^ (m + 1))⁻¹ := by
    rw [eq_mul_inv_iff_mul_eq₀ hne, hm]
    ring
  have hls : V.Ge 0 ((V.l : C) * s) := by
    rw [els]
    refine hTI.mul_int ?_
    unfold VF.Ge
    rw [AddValuation.map_inv, hv1]
    simp
  have hll : V.MM ((V.l : C) ^ V.l * s) := by
    have e5 : (V.l : C) ^ V.l = (V.l : C) ^ (m + 1) * (V.l : C) := by
      rw [← pow_succ]
      congr 1
    rw [e5, mul_assoc]
    exact mm_mul_ge hmm hls
  have e : (V.l : C) * s - Y.aLin U v = ((V.l : C) * s - (V.l : C) ^ V.l * s - Y.aLin U v) + (V.l : C) ^ V.l * s := by
    ring
  rw [e]
  exact mm_add hA hll
end ZeroAxisEmbedding
end Formalism.L2.FormalSeriesBounds
end
end
section
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Classical
namespace Formalism.L2.FormalSeriesBounds
theorem curve_linear_term_unconditional : CurveLinearTermCondition := by
  intro C _ _ V O _ _ dd Y γ U hγ hL v hv
  exact ZeroAxisEmbedding.curve_coefficient_linear_term Y hγ hL v hv
end Formalism.L2.FormalSeriesBounds
end
end
section
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Classical
namespace Formalism.L2.FormalSeriesBounds.FunEq
open Formalism.L2.FormalSeriesBounds Formalism.L2.FormalSeriesBounds.PartialDerivEval Formalism.L2.FormalSeriesBounds.FirstUnitSeriesIntegrality Formalism.L2.FormalSeriesBounds.MulLFrob Formalism.L2.FormalSeriesBounds.LiftedCoordinateEvaluation
  ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ MvPowerSeries
variable {C : Type} [Field C] [CharZero C] {dd : ℕ} {V : VF C} {O : Type} [CommRing O] [StarRing O]
theorem pderiv_first_unit_series_maximal (Y : FBChart C V O dd) (i : Fin dd) : MaximalIdealCongruence.MMS V (pderiv C ((0 : Fin 2), i) Y.u1) := by
  have hu : Y.u1 = FB.expS C (evl Y V.l Y.h - (V.l : C) • Y.h) := rfl
  have hE0 : constantCoeff (evl Y V.l Y.h - (V.l : C) • Y.h) = 0 := by
    rw [map_sub, show (V.l : C) • Y.h = ((V.l : ℕ) : PS C 2 dd) * Y.h by
      rw [Nat.cast_smul_eq_nsmul, nsmul_eq_mul], map_mul, PartialDerivEval.h_const, mul_zero, sub_zero]
    exact FirstUnitSeriesIntegrality.height_multiple_constantCoeff Y V.l
  have hd : pderiv C ((0 : Fin 2), i) Y.u1 =
      (V.l : PS C 2 dd) * (Y.u1 * ∑ m, (Pm Y m - evl Y V.l (Pm Y m)) * logJacobianTwoPoints Y m i) := by
    rw [hu, PartialDerivEval.pderiv_expS hE0, dE, ← hu]; ring
  have hint : IntS V (Y.u1 * ∑ m, (Pm Y m - evl Y V.l (Pm Y m)) * logJacobianTwoPoints Y m i) := by
    refine PartialDerivEval.intS_mul (first_unit_series_integral C V O dd Y)
      (PartialDerivEval.intS_sum _ fun m _ => PartialDerivEval.intS_mul ?_ ?_)
    · have hP : IntS V (Pm Y m) := by
        refine PartialDerivEval.intS_ev constant_zero_lift_triple (fun k j => ?_) (PartialDerivEval.intS_pderiv Y.intPh1 _)
        fin_cases k
        · exact PartialDerivEval.intS_X _
        · exact PartialDerivEval.intS_zero
        · exact PartialDerivEval.intS_X _
      have hP' : IntS V (evl Y V.l (Pm Y m)) := by
        refine PartialDerivEval.intS_ev (constant_zero_double_multiplication Y V.l) (fun k j => ?_) hP
        fin_cases k
        · exact FirstUnitSeriesIntegrality.double_multiplication_integral Y.B.G Y.intF V.l j
        · exact PartialDerivEval.intS_X _
      rw [sub_eq_add_neg]
      exact PartialDerivEval.intS_add hP (PartialDerivEval.intS_neg hP')
    · refine PartialDerivEval.intS_ev (PartialDerivEval.z0_1 _ z0P0) (fun k j => ?_) (MulLFrob.JL_int Y m i)
      fin_cases k
      exact PartialDerivEval.intS_X _
  rw [hd]; exact MaximalIdealCongruence.mms_l_mul hint
end Formalism.L2.FormalSeriesBounds.FunEq
end
end
section
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Classical
namespace Formalism.L2.FormalSeriesBounds.FunEq
open Formalism.L2.FormalSeriesBounds Formalism.L2.FormalSeriesBounds.PartialDerivEval Formalism.L2.FormalSeriesBounds.FirstUnitSeriesIntegrality Formalism.L2.FormalSeriesBounds.MulLFrob Formalism.L2.FormalSeriesBounds.LiftedCoordinateEvaluation
  ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ MvPowerSeries
variable {C : Type} [Field C] [CharZero C] {dd : ℕ} {V : VF C} {O : Type} [CommRing O] [StarRing O]
theorem UU_frob (Y : FBChart C V O dd) {w : Pt C 3 dd} (hw0 : ∀ j, constantCoeff (w j) = 0)
    (hw : ∀ j, IntS V (w j)) (hd : ∀ i j, pderiv C ((0 : Fin 3), i) (w j) = 0) : FrobD V (UU Y w) := by
  intro i
  unfold UU
  rw [d_ev_keep hw0 i (hd i)]
  exact MaximalIdealCongruence.MMS.ev_of (constant_zero_two_points _ (z0p3 0) hw0) (int_two _ (triple_coordinate_integral 0) hw) (pderiv_first_unit_series_maximal Y i)
end Formalism.L2.FormalSeriesBounds.FunEq
end
end
section
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Classical
namespace Formalism.L2.FormalSeriesBounds.FunEq
open Formalism.L2.FormalSeriesBounds Formalism.L2.FormalSeriesBounds.PartialDerivEval Formalism.L2.FormalSeriesBounds.FirstUnitSeriesIntegrality Formalism.L2.FormalSeriesBounds.MulLFrob Formalism.L2.FormalSeriesBounds.LiftedCoordinateEvaluation
  ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ MvPowerSeries
variable {C : Type} [Field C] [CharZero C] {dd : ℕ} {V : VF C} {O : Type} [CommRing O] [StarRing O]
theorem UU_int (Y : FBChart C V O dd) {w : Pt C 3 dd} (hw0 : ∀ j, constantCoeff (w j) = 0)
    (hw : ∀ j, IntS V (w j)) : IntS V (UU Y w) :=
  intS_ev (constant_zero_two_points _ (z0p3 0) hw0) (int_two _ (triple_coordinate_integral 0) hw) (first_unit_series_integral C V O dd Y)
end Formalism.L2.FormalSeriesBounds.FunEq
end
end
section
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Classical
namespace Formalism.L2.FormalSeriesBounds.FunEq
open Formalism.L2.FormalSeriesBounds Formalism.L2.FormalSeriesBounds.PartialDerivEval Formalism.L2.FormalSeriesBounds.FirstUnitSeriesIntegrality Formalism.L2.FormalSeriesBounds.MulLFrob Formalism.L2.FormalSeriesBounds.LiftedCoordinateEvaluation
  ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ MvPowerSeries
variable {C : Type} [Field C] [CharZero C] {dd : ℕ} {V : VF C} {O : Type} [CommRing O] [StarRing O]
theorem coeff_U_eq (Y : FBChart C V O dd) (u : Fin dd → C) (hu : ∀ i, V.Ge 0 (u i)) (γ : Fin 2 × Fin dd →₀ ℕ) :
    V.MM (Phi V u (UU Y (SS Y.B.G)) γ - Phi V u (UU Y (p3 1)) γ - Phi V u (UU Y (p3 2)) γ -
      Phi V u (Y.B.ph2 ^ V.l) γ + Phi V u (QQ Y) γ) := by
  have hU : ∀ {w : Pt C 3 dd}, (∀ j, constantCoeff (w j) = 0) → (∀ j, IntS V (w j)) →
      (∀ i j, pderiv C ((0 : Fin 3), i) (w j) = 0) → IntS V (UU Y w) ∧ FrobD V (UU Y w) ∧ ev (rz 2) (UU Y w) = 1 :=
    fun hw0 hw hd => ⟨UU_int Y hw0 hw, UU_frob Y hw0 hw hd, UU_one Y hw0⟩
  obtain ⟨iS, fS, oS⟩ := hU (triple_sum_constantCoeff Y.B.G) (SS_int Y.B.G Y.intF) (SS_d Y.B.G)
  obtain ⟨i1, f1, o1⟩ := hU (z0p3 1) (fun j => triple_coordinate_integral 1 j) (fun i j => triple_point_pderiv_first_zero 1 (by decide) i j)
  obtain ⟨i2, f2, o2⟩ := hU (z0p3 2) (fun j => triple_coordinate_integral 2 j) (fun i j => triple_point_pderiv_first_zero 2 (by decide) i j)
  have iQ := QQ_int Y
  have iP : IntS V (Y.B.ph2 ^ V.l) := intS_pow Y.intPh2 _
  have i12 : IntS V (UU Y (p3 1) * UU Y (p3 2)) := intS_mul i1 i2
  have f12 : FrobD V (UU Y (p3 1) * UU Y (p3 2)) := frobD_mul i1 i2 f1 f2
  have o12 : ev (rz 2) (UU Y (p3 1) * UU Y (p3 2)) = 1 := by rw [ev_mul (constant_zero_restrict_points 2), o1, o2, one_mul]
  unfold Phi
  rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine GmExArith.mm_sum fun i _ => ?_
  have cS := coeff_mul_cong iS iQ (frobX_of iS fS) (frobX_of iQ (QQ_frob Y)) oS (QQ_one Y) i γ
  have cR1 := coeff_mul_cong i12 iP (frobX_of i12 f12) (frobX_of iP (second_pairing_pow_frobenius Y)) o12 (second_pairing_pow_restrict_one Y) i γ
  have cR2 := coeff_mul_cong i1 i2 (frobX_of i1 f1) (frobX_of i2 f2) o1 o2 i γ
  rw [ident] at cS
  have e : u i ^ V.l * coeff (ix i V.l γ) (UU Y (SS Y.B.G)) - u i ^ V.l * coeff (ix i V.l γ) (UU Y (p3 1)) -
      u i ^ V.l * coeff (ix i V.l γ) (UU Y (p3 2)) - u i ^ V.l * coeff (ix i V.l γ) (Y.B.ph2 ^ V.l) +
      u i ^ V.l * coeff (ix i V.l γ) (QQ Y) =
      u i ^ V.l * (-(coeff (ix i V.l γ) (UU Y (p3 1) * UU Y (p3 2) * Y.B.ph2 ^ V.l) -
        coeff (ix i V.l γ) (UU Y (SS Y.B.G)) - coeff (ix i V.l γ) (QQ Y)) +
        (coeff (ix i V.l γ) (UU Y (p3 1) * UU Y (p3 2) * Y.B.ph2 ^ V.l) -
          coeff (ix i V.l γ) (UU Y (p3 1) * UU Y (p3 2)) - coeff (ix i V.l γ) (Y.B.ph2 ^ V.l)) +
        (coeff (ix i V.l γ) (UU Y (p3 1) * UU Y (p3 2)) - coeff (ix i V.l γ) (UU Y (p3 1)) -
          coeff (ix i V.l γ) (UU Y (p3 2)))) := by ring
  rw [e]
  exact GmExArith.mm_int_mul ((hu i).pow _) (GmExArith.mm_add (GmExArith.mm_add (GmExArith.mm_neg cS) cR1) cR2)
end Formalism.L2.FormalSeriesBounds.FunEq
end
end
section
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Classical
namespace Formalism.L2.FormalSeriesBounds
open FunEq MvPowerSeries ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ
theorem funEqCore_holds : FunEqCoreSt := by
  intro C _ _ V O _ _ dd Y u hu hV1 μ
  have hS := link Y u (addOf Y.B.G.F (pt C (n := 2) dd 0) (pt C dd 1))
    (fun j => PartialDerivEval.const_ev (PartialDerivEval.z0_pp 0 1) (Y.B.G.const j)) (SS Y.B.G) (triple_sum_constantCoeff _) (SS_d _)
    (fun j => by
      show ev (rz 2) (ev (n := 3) ![p3 1, p3 2] (Y.B.G.F j)) = _
      rw [PartialDerivEval.ev_ev (PartialDerivEval.z0_pp 1 2) (constant_zero_restrict_points 2)]
      congr 1
      funext k m
      fin_cases k
      · exact PartialDerivEval.ev_X (constant_zero_restrict_points 2) 1 m
      · exact PartialDerivEval.ev_X (constant_zero_restrict_points 2) 2 m) μ
  have h1 := link Y u (pt C (n := 2) dd 0) (fun j => PartialDerivEval.z0_pt 0 j) (p3 1) (z0p3 1)
    (fun i j => triple_point_pderiv_first_zero 1 (by decide) i j) (fun j => PartialDerivEval.ev_X (constant_zero_restrict_points 2) 1 j) μ
  have h2 := link Y u (pt C (n := 2) dd 1) (fun j => PartialDerivEval.z0_pt 1 j) (p3 2) (z0p3 2)
    (fun i j => triple_point_pderiv_first_zero 2 (by decide) i j) (fun j => PartialDerivEval.ev_X (constant_zero_restrict_points 2) 2 j) μ
  unfold cobd
  rw [map_sub, map_sub, map_sub, hS, h1, h2]
  have hA := coeff_U_eq Y u hu μ
  have hB := phiP Y u hu μ
  have hC := phiQ Y u hu hV1 μ
  have e : Phi V u (UU Y (SS Y.B.G)) μ - Phi V u (UU Y (p3 1)) μ - Phi V u (UU Y (p3 2)) μ -
      coeff μ (frobTw V.l (Y.chartLinearTerm u)) =
      (Phi V u (UU Y (SS Y.B.G)) μ - Phi V u (UU Y (p3 1)) μ - Phi V u (UU Y (p3 2)) μ -
        Phi V u (Y.B.ph2 ^ V.l) μ + Phi V u (QQ Y) μ) +
      (Phi V u (Y.B.ph2 ^ V.l) μ - coeff μ (frobTw V.l (Y.chartLinearTerm u))) - Phi V u (QQ Y) μ := by ring
  rw [e]
  exact GmExArith.mm_sub (GmExArith.mm_add hA hB) hC
end Formalism.L2.FormalSeriesBounds
end
end
section
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Classical
namespace Formalism.L2.FormalSeriesBounds
namespace SelfLinear
open Formalism.IncomingBounds ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ MaximalIdealCongruence RowTiePE0 RowTiePProj RowTiePLSmall
variable {C : Type} [Field C] [CharZero C] {V : VF C} {O : Type} [CommRing O] [StarRing O] {dd : ℕ}
theorem aLin_int (Y : FBChart C V O dd) {u v : Fin dd → C} (hu : ∀ i, V.Ge 0 (u i)) (hv : ∀ i, V.Ge 0 (v i)) :
    V.Ge 0 (Y.aLin u v) :=
  VF.Ge.sum fun j _ => (hv j).mul_int (intS_aOf Y (first_unit_series_integral C V O dd Y) u hu _)
end SelfLinear
end Formalism.L2.FormalSeriesBounds
end
end
section
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Classical
namespace Formalism.L2.FormalSeriesBounds
namespace SelfLinear
open Formalism.IncomingBounds ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ MaximalIdealCongruence RowTiePE0 RowTiePProj RowTiePLSmall
variable {C : Type} [Field C] [CharZero C] {V : VF C} {O : Type} [CommRing O] [StarRing O] {dd : ℕ}
section Self2
variable {d : ℕ} [NeZero d] {I0 : Type} [Fintype I0]
theorem onType (Y : FBChart C V O dd) (p : SelfData Y d I0) (g : Fin 2) (a0 : ZMod d) (u0 : Fin dd → C)
    (hu0 : ∀ i, V.Ge 0 (u0 i)) (q : I0) (hq : a0 + 1 = p.ty0 q + p.hd)
    (hc0 : V.MM (∑ col, Y.aLin (fun i => p.gm a0 col g * u0 i) (fun i => p.gm (p.ty0 q) col (1 - g) * p.e q i))) :
    V.MM (Y.aLin u0 (p.e q)) := by
  have hty : p.ty0 q = a0 + 1 + p.hd := by
    rw [hq, add_assoc, p.hd_two, add_zero]
  have hL := aLin_int Y hu0 (p.e_int q)
  have e1 : ∑ col, Y.aLin (fun i => p.gm a0 col g * u0 i) (fun i => p.gm (p.ty0 q) col (1 - g) * p.e q i) =
      (∑ col, p.gm a0 col g ^ V.l * p.gm (a0 + 1 + p.hd) col (1 - g)) * Y.aLin u0 (p.e q) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun col _ => ?_
    rw [aLin_mul_left, aLin_mul_right, hty]
    ring
  rw [e1] at hc0
  have hS : V.MM (1 - ∑ col, p.gm a0 col g ^ V.l * p.gm (a0 + 1 + p.hd) col (1 - g)) := by
    rw [← SelfData.gm_pair Y p (a0 + 1) g, ← Finset.sum_sub_distrib]
    refine mm_sum _ _ fun col _ => ?_
    rw [← sub_mul]
    exact mm_mul_ge (gm_frob Y p a0 col g) (SelfData.gm_int Y p _ _ _)
  have e2 : Y.aLin u0 (p.e q) =
      (1 - ∑ col, p.gm a0 col g ^ V.l * p.gm (a0 + 1 + p.hd) col (1 - g)) * Y.aLin u0 (p.e q) +
        (∑ col, p.gm a0 col g ^ V.l * p.gm (a0 + 1 + p.hd) col (1 - g)) * Y.aLin u0 (p.e q) := by ring
  rw [e2]
  exact mm_add (mm_mul_ge hS hL) hc0
end Self2
end SelfLinear
end Formalism.L2.FormalSeriesBounds
end
end
section
noncomputable section
open MvPowerSeries ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ
namespace Formalism.L2.FormalSeriesBounds
namespace RowTiePE0
section Seq
variable {C : Type} [Field C] {V : VF C}
end Seq
end RowTiePE0
end Formalism.L2.FormalSeriesBounds
end
end
section
noncomputable section
open MvPowerSeries ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ
namespace Formalism.L2.FormalSeriesBounds
namespace RowTiePE0
section Seq
variable {C : Type} [Field C] {V : VF C}
end Seq
end RowTiePE0
end Formalism.L2.FormalSeriesBounds
end
end
section
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Classical
namespace Formalism.L2.FormalSeriesBounds
namespace SelfLinear
open Formalism.IncomingBounds ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ MaximalIdealCongruence RowTiePE0 RowTiePProj RowTiePLSmall
variable {C : Type} [Field C] [CharZero C] {V : VF C} {O : Type} [CommRing O] [StarRing O] {dd : ℕ}
section Self2
variable {d : ℕ} [NeZero d] {I0 : Type} [Fintype I0]
theorem orth (hAdj : ALinAdjSt) (Y : FBChart C V O dd) (p : SelfData Y d I0) (a0 : ZMod d) (u0 : Fin dd → C)
    (hu0 : ∀ i, V.Ge 0 (u0 i)) (heig : ∀ β, linAct (Y.B.A.act β) u0 = p.em a0 β • u0) (hV1 : Y.FirstVanishingAt u0)
    (q : I0) (hq : a0 + 1 ≠ p.ty0 q + p.hd) : V.MM (Y.aLin u0 (p.e q)) := by
  obtain ⟨β, hβ⟩ := p.em_sep (a0 + 1) (p.ty0 q + p.hd) hq
  obtain ⟨e, eb, he, heb, -, hadj⟩ := adj_seq hAdj Y (fun _ => β) (actCv_const Y β) (actCv_const Y (star β))
  have e1 : linAct e u0 = p.em a0 β • u0 := linAct_of_lim Y he (fun _ => heig β) (tends_const _)
  have e2 : linAct eb (p.e q) = p.em (p.ty0 q + p.hd) β • p.e q :=
    linAct_of_lim Y (s := fun _ => star β) heb (fun _ => by rw [p.e_eig, p.em_conj]) (tends_const _)
  have h := hadj u0 hu0 hV1 (p.e q) (p.e_int q)
  rw [e1, e2] at h
  have f1 : Y.aLin (p.em a0 β • u0) (p.e q) = p.em a0 β ^ V.l * Y.aLin u0 (p.e q) :=
    aLin_mul_left Y (p.em a0 β) u0 (p.e q)
  have f2 : Y.aLin u0 (p.em (p.ty0 q + p.hd) β • p.e q) = p.em (p.ty0 q + p.hd) β * Y.aLin u0 (p.e q) :=
    aLin_mul_right Y _ u0 (p.e q)
  rw [f1, f2] at h
  have hL := aLin_int Y hu0 (p.e_int q)
  refine mm_of_unit_mul hβ ?_
  have e3 : (p.em (a0 + 1) β - p.em (p.ty0 q + p.hd) β) * Y.aLin u0 (p.e q) =
      (p.em (a0 + 1) β - p.em a0 β ^ V.l) * Y.aLin u0 (p.e q) +
        (p.em a0 β ^ V.l * Y.aLin u0 (p.e q) - p.em (p.ty0 q + p.hd) β * Y.aLin u0 (p.e q)) := by ring
  rw [e3]
  exact mm_add (mm_mul_ge (p.em_frob a0 β) hL) h
end Self2
end SelfLinear
end Formalism.L2.FormalSeriesBounds
end
end
section
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Classical
namespace Formalism.L2.FormalSeriesBounds
open Formalism.IncomingBounds ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ MaximalIdealCongruence RowTiePE0 RowTiePProj RowTiePLSmall SelfLinear
theorem noLin_self (hAdj : ALinAdjSt) (hPL : ProjLieSelfSt) {C : Type} [Field C] [CharZero C] {V : VF C}
    {O : Type} [CommRing O] [StarRing O] {dd : ℕ} (Y : FBChart C V O dd) {d : ℕ} [NeZero d] {I0 : Type} [Fintype I0]
    (p : SelfData Y d I0) (g : Fin 2) (a0 : ZMod d) (u0 : Fin dd → C) (hu0 : ∀ i, V.Ge 0 (u0 i))
    (heig : ∀ β, linAct (Y.B.A.act β) u0 = p.em a0 β • u0) (hV1 : Y.FirstVanishingAt u0)
    (hc0 : ∀ q : I0, V.MM (∑ col, Y.aLin (fun i => p.gm a0 col g * u0 i)
      (fun i => p.gm (p.ty0 q) col (1 - g) * p.e q i))) :
    ∀ v : Fin dd → C, (∀ i, V.Ge 0 (v i)) → V.MM (Y.aLin u0 v) := by
  intro v hv
  have hq : ∀ q, V.MM (Y.aLin u0 (p.e q)) := fun q => by
    by_cases h : a0 + 1 = p.ty0 q + p.hd
    · exact onType Y p g a0 u0 hu0 q h (hc0 q)
    · exact orth hAdj Y p a0 u0 hu0 heig hV1 q h
  obtain ⟨ε, hε, hε1, hεx⟩ := p.em_unr
  have hl2 : 2 ≤ V.l := V.l_prime.two_le
  have hεs := star_rel hε
  have hεs1 : ∀ a, V.MM (p.em a (star ε) - 1) := fun a => by rw [p.em_conj]; exact hε1 _
  have hεsx : ∀ x : O, (∀ a, V.MM (p.em a x)) → ∃ y, star ε * x = (V.l : O) * y := by
    intro x hx
    obtain ⟨y, hy⟩ := hεx (star x) fun a => by rw [p.em_conj]; exact hx _
    refine ⟨star y, ?_⟩
    have h := congrArg star hy
    simp only [star_mul, star_star, star_natCast] at h
    rw [mul_comm, h, mul_comm]
  have cvA : ActCv Y (fun n => ε ^ V.l ^ n) := fun N i μ => by
    obtain ⟨n0, h⟩ := lSmall_holds C V O dd Y (fun n => ε ^ V.l ^ (n + 1)) (fun n => ε ^ V.l ^ n)
      (pow_cong hl2 hε) N i μ
    exact ⟨n0, h⟩
  have cvB : ActCv Y (fun n => star ε ^ V.l ^ n) := fun N i μ => by
    obtain ⟨n0, h⟩ := lSmall_holds C V O dd Y (fun n => star ε ^ V.l ^ (n + 1)) (fun n => star ε ^ V.l ^ n)
      (pow_cong hl2 hεs) N i μ
    exact ⟨n0, h⟩
  have sA : (fun n => star (ε ^ V.l ^ n)) = fun n => star ε ^ V.l ^ n := funext fun n => star_pow _ _
  obtain ⟨e, eb, he, heb, hib, hadj⟩ := adj_seq hAdj Y (fun n => ε ^ V.l ^ n) cvA (by rw [sA]; exact cvB)
  simp only [star_pow] at heb
  have e1 : linAct e u0 = (1 : C) • u0 :=
    linAct_of_lim Y he (χ := fun n => p.em a0 ε ^ V.l ^ n) (fun n => by rw [heig, map_pow]) (tends_pow_one (hε1 a0))
  rw [one_smul] at e1
  obtain ⟨b, hb⟩ := hPL C V O dd Y d I0 p (star ε) hεs hεs1 hεsx eb heb v
  obtain ⟨wd, hwd, hsat⟩ := p.e_sat
  have hbint : ∀ c, V.Ge 0 (b c) := by
    intro c
    have e : b c = ∑ x, linAct eb v x * wd x c := by
      rw [hb]
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
      rw [Finset.sum_comm]
      have : ∀ c', ∑ x, b c' * p.e c' x * wd x c = b c' * (if c' = c then 1 else 0) := by
        intro c'
        rw [← hsat c' c, Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ => ?_
        ring
      simp only [this, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    rw [e]
    exact VF.Ge.sum fun x _ => (linAct_int hib hv x).mul_int (hwd x c)
  have h := hadj u0 hu0 hV1 v hv
  rw [e1, hb, aLin_sum_right] at h
  have e2 : Y.aLin u0 v = (Y.aLin u0 v - ∑ c, b c * Y.aLin u0 (p.e c)) + ∑ c, b c * Y.aLin u0 (p.e c) := by ring
  rw [e2]
  exact mm_add h (mm_sum _ _ fun c _ => mm_mul_ge' (hbint c) (hq c))
end Formalism.L2.FormalSeriesBounds
end
end
section
set_option autoImplicit false
namespace Formalism.L2.FormalSeriesBounds
theorem noLinSelf_of (hAdj : ALinAdjSt) (hPL : ProjLieSelfSt) : NoLinSelfSt :=
  fun _ _ _ _ _ _ _ _ Y _ _ _ _ p g a0 u0 hu0 heig hV1 hc0 => noLin_self hAdj hPL Y p g a0 u0 hu0 heig hV1 hc0
end Formalism.L2.FormalSeriesBounds
end
section
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Classical
namespace Formalism.L2.FormalSeriesBounds
open Formalism.IncomingBounds ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ
section Wit
variable {C : Type} [Field C] {d : ℕ} {I : Fin 2 → Type} [∀ g, Fintype (I g)] {κ : Type} [Fintype κ]
theorem RawChart.mem_tySet_iff (X : RawChart C d I κ) (V : VF C) (g : Fin 2) (x : ℕ → I g ⊕ JJ I g → C) :
    x ∈ X.TySet V g ↔ ∃ γ lam, X.TyWit V g x γ lam := Iff.rfl
end Wit
end Formalism.L2.FormalSeriesBounds
end
end
section
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Classical
namespace Formalism.L2.FormalSeriesBounds
open Formalism.IncomingBounds ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ
open SelfAdjointTop MaximalIdealCongruence
theorem rank_maximal_self_core (hV1 : FirstVanishingCore) (hFE : FunEqCoreSt) (hC0 : CurveLinearTermCondition) (hNL : NoLinSelfSt) :
    RankMaximalSelfOfNondegenerate := by
  intro C _ _ V O _ _ dd Y d _ I0 _ p hN hrk Hc hAlt g a hbig w x hG hc0 c
  by_contra hwc
  have hl := V.l_prime.two_le
  obtain ⟨γ, lam, hγ, hlam, hlg, hfil⟩ := ((Y.rawSelf p).mem_tySet_iff V g x).1 hG.1.1
  have h0 : x 0 = Sum.elim w 0 := hG.1.2.1
  have h1 : ∀ c, x 1 (Sum.inl c) = 0 := hG.2
  have hγ0 : ∀ s, MvPowerSeries.constantCoeff (γ s) = 0 := fun s => (hγ s).1

  obtain ⟨a0, ha0⟩ : ∃ a0 : ZMod d, ∀ c : I0, w c ≠ 0 → p.ty0 c = a0 := by
    refine ⟨if g = 0 then a else a + p.hd, fun c' hw => ?_⟩
    by_contra hne
    apply hw
    have h2 := hG.1.2.2 0 (Sum.inl c') (by
      show (if g = 0 then p.ty0 c' else p.ty0 c' + p.hd) ≠ a + ((0 : ℕ) : ZMod d)
      rw [Nat.cast_zero, add_zero]
      by_cases hg : g = 0
      · rw [if_pos hg] at hne ⊢
        exact hne
      · rw [if_neg hg] at hne ⊢
        intro h3
        apply hne
        rw [← h3, add_assoc, p.hd_two, add_zero])
    rw [h0] at h2
    exact h2
  have hwI : ∀ c : I0, V.Ge 0 (w c) := fun c' => by
    have h2 := (Hc g).t2 x hG.1.1 0 (fun i hi => absurd hi (Nat.not_lt_zero _)) (Sum.inl c')
    rw [h0] at h2
    exact h2
  let u0 : Fin dd → C := fun i => ∑ c : I0, w c * p.e c i
  let U : Fin 2 → Fin dd → C := fun col i => p.gm a0 col g * u0 i
  let γc : Fin 2 → Fin dd → PowerSeries C := fun col i => γ (col, i)
  have hu0I : ∀ i, V.Ge 0 (u0 i) := fun i => VF.Ge.sum fun c' _ => VF.Ge.mul_int (hwI c') (p.e_int c' i)
  have hgI : ∀ b r s, V.Ge 0 (p.gm b r s) := fun b r s => SelfData.gm_int Y p b r s
  have hUI : ∀ col i, V.Ge 0 (U col i) := fun col i => VF.Ge.mul_int (hgI _ _ _) (hu0I i)
  have hU : ∀ col i, ∑ c : I0, (Y.rawSelf p).u g c (col, i) * w c = U col i := by
    intro col i
    show ∑ c : I0, (p.gm (p.ty0 c) col g * p.e c i) * w c = p.gm a0 col g * ∑ c : I0, w c * p.e c i
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun c' _ => ?_
    by_cases hw : w c' = 0
    · rw [hw]; ring
    · rw [ha0 c' hw]; ring
  have hcv : ∀ col, IsCv V (γc col) := fun col i => hγ (col, i)
  have hcol : ∀ (col : Fin 2) (f : MvPowerSeries (Fin dd) C), alongCv γ (inCol col f) = alongCv (γc col) f :=
    fun col f => subst_inCol hγ0 col f
  have hLg : ∀ col, Y.LgLin (γc col) (U col) := by
    intro col i
    have h2 : alongCv (γc col) (un1 (Y.lg i)) =
        ∑ c : I0, (Y.rawSelf p).u g c (col, i) • tyS V.l (fun s => x s (Sum.inl c)) := by
      rw [← hcol]
      exact hlg (col, i)
    rw [h2, ← hU]
    exact agr_of_ty (I := fun _ => I0) h0 h1 _

  obtain ⟨col, hcolU⟩ : ∃ col, ¬ V.MM (p.gm a0 col g) := by
    by_contra hall
    push Not at hall
    apply not_mm_one (V := V)
    rw [← SelfData.gm_pair Y p a0 g]
    exact mm_sum _ _ fun r _ => mm_mul_ge (hall r) (hgI _ _ _)
  have hV1U : ∀ r, Y.FirstVanishingAt (U r) := fun r => hV1 C V O dd Y (γc r) (U r) (hcv r) (hLg r)
  have hV1u : Y.FirstVanishingAt u0 := first_vanishing_of_unit_smul Y hcolU (hgI _ _ _) (hV1U col)
  have heig : ∀ β, linAct (Y.B.A.act β) u0 = p.em a0 β • u0 := by
    intro β
    show linAct (Y.B.A.act β) (fun i => ∑ c : I0, w c * p.e c i) = _
    rw [linAct_comb]
    funext i
    show ∑ c : I0, w c * linAct (Y.B.A.act β) (p.e c) i = p.em a0 β * ∑ c : I0, w c * p.e c i
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun c' _ => ?_
    rw [p.e_eig]
    show w c' * (p.em (p.ty0 c') β * p.e c' i) = _
    by_cases hw : w c' = 0
    · rw [hw]; ring
    · rw [ha0 c' hw]; ring

  have hlink : ∀ q : I0, V.MM (∑ r, Y.aLin (U r) (fun i => p.gm (p.ty0 q) r (1 - g) * p.e q i)) := by
    intro q
    have hq := congrArg (PowerSeries.coeff V.l) (hfil q)
    rw [tyS_coeff_l hl, map_add, map_sub, map_sum] at hq
    have hz : ∑ c : I0, PowerSeries.coeff V.l (if (Y.rawSelf p).ty g c = (Y.rawSelf p).ty (1 - g) q then
        (Y.rawSelf p).sg1 ((Y.rawSelf p).u g c) ((Y.rawSelf p).u (1 - g) q) • tyS V.l (fun s => x s (Sum.inl c))
        else 0) = 0 := by
      refine Finset.sum_eq_zero fun c' _ => ?_
      split_ifs
      · rw [map_smul, tyS_coeff_l hl, h1 c', smul_zero]
      · rw [map_zero]
    rw [hz, add_zero] at hq
    have hsg : alongCv γ ((Y.rawSelf p).sg ((Y.rawSelf p).u (1 - g) q)) =
        ∑ r, alongCv (γc r) (un1 (Y.sgP fun i => p.gm (p.ty0 q) r (1 - g) * p.e q i)) := by
      rw [Y.rawSelf_sg p, Fin.sum_univ_two, Fin.sum_univ_two, ← hcol, ← hcol, Y.rawCol_sg, Y.rawCol_sg]
      exact MvPowerSeries.subst_add (MvPowerSeries.hasSubst_of_constantCoeff_zero hγ0) _ _
    rw [hsg, map_sum] at hq
    have hc := hc0 q
    have hc' : V.MM ((V.l : C) * x 1 (Sum.inr q)) := hc
    rw [hq] at hc'
    have hvI : ∀ r i, V.Ge 0 (p.gm (p.ty0 q) r (1 - g) * p.e q i) :=
      fun r i => VF.Ge.mul_int (hgI _ _ _) (p.e_int q i)
    have hL := fun r => hC0 C V O dd Y (γc r) (U r) (hcv r) (hLg r) _ (hvI r)
    have e : ∑ r, Y.aLin (U r) (fun i => p.gm (p.ty0 q) r (1 - g) * p.e q i) =
        (V.l : C) * PowerSeries.coeff V.l (lam q) -
          (V.l : C) * (PowerSeries.coeff V.l (lam q) -
            ∑ r, PowerSeries.coeff V.l (alongCv (γc r) (un1 (Y.sgP fun i => p.gm (p.ty0 q) r (1 - g) * p.e q i)))) -
          ∑ r, ((V.l : C) * PowerSeries.coeff V.l
            (alongCv (γc r) (un1 (Y.sgP fun i => p.gm (p.ty0 q) r (1 - g) * p.e q i))) -
              Y.aLin (U r) (fun i => p.gm (p.ty0 q) r (1 - g) * p.e q i)) := by
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
      ring
    rw [e]
    exact mm_sub (mm_sub (mm_l_mul ((hlam q).2 _)) hc') (mm_sum _ _ fun r _ => hL r)
  have hnl := hNL C V O dd Y d I0 p g a0 u0 hu0I heig hV1u hlink

  have hfun : (fun i => PowerSeries.coeff 1 (γc col i)) = U col :=
    funext fun i => coeff1_of_lgLin Y (hcv col) (hLg col) i
  obtain ⟨b, hb, hbc⟩ := first_step_second_half C V Y.algClosed dd Y.B.G Y.intF (Y.aOf (U col)) (Y.chartLinearTerm (U col))
    (intS_aOf Y (first_unit_series_integral C V O dd Y) _ (hUI col)) (intS_c2lin Y _ (hUI col))
    (fun j => by
      rw [coeff_aOf_smul Y (p.gm a0 col g) u0, ← aLin_single]
      refine mm_mul_ge' ((hgI _ _ _).pow _) (hnl _ fun i => ?_)
      by_cases hij : i = j
      · subst hij; rw [Pi.single_eq_same]; exact VF.Ge.one
      · rw [Pi.single_eq_of_ne hij]; exact VF.Ge.zero 0)
    (hFE C V O dd Y (U col) (hUI col) (hV1U col))
  refine hN (γc col) (hcv col) ?_ ?_ ⟨b, hb, ?_⟩
  · by_contra hall
    push Not at hall
    apply hwc
    have hall' : ∀ i, V.MM (U col i) := fun i => by rw [← congrFun hfun i]; exact hall i
    have hu0M : ∀ i, V.MM (u0 i) := fun i => mm_of_unit_mul hcolU (hgI _ _ _) (hall' i)
    obtain ⟨wd, hwd, hsat⟩ := p.e_sat
    have e : w c = ∑ i, u0 i * wd i c := by
      show w c = ∑ i, (∑ c' : I0, w c' * p.e c' i) * wd i c
      simp only [Finset.sum_mul]
      rw [Finset.sum_comm]
      have : ∀ c' : I0, ∑ i, w c' * p.e c' i * wd i c = w c' * (if c' = c then 1 else 0) := by
        intro c'
        rw [← hsat c' c, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => by ring
      simp only [this, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    rw [e]
    exact mm_sum _ _ fun i _ => mm_mul_ge (hu0M i) (hwd i c)
  · intro i μ hμ0 hμ1
    rw [hom_of_lgLin Y (hcv col) (hLg col) i μ hμ0 hμ1]
    exact mm_zero
  · rw [hfun]
    exact hbc
end Formalism.L2.FormalSeriesBounds
end
end
section
set_option autoImplicit false
namespace Formalism.L2.FormalSeriesBounds
theorem rank_maximal_self_of_projection (hV1 : FirstVanishingCore) (hFE : FunEqCoreSt) (hC0 : CurveLinearTermCondition) (hAdj : ALinAdjSt) (hPL : ProjLieSelfSt) :
    RankMaximalSelfOfNondegenerate :=
  rank_maximal_self_core hV1 hFE hC0 (noLinSelf_of hAdj hPL)
end Formalism.L2.FormalSeriesBounds
end
section
set_option autoImplicit false
namespace Formalism.L2.FormalSeriesBounds
theorem rank_maximal_self_of_eigen (hV1 : FirstVanishingCore) (hFE : FunEqCoreSt) (hC0 : CurveLinearTermCondition) (hAdj : ALinAdjSt)
    (hE : RowTiePKey.KeyEigSt) : RankMaximalSelfOfNondegenerate :=
  rank_maximal_self_of_projection hV1 hFE hC0 hAdj (projLieSelf_of hE)
end Formalism.L2.FormalSeriesBounds
end
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open Formalism Formalism.L2 Formalism.L2.FormalSeriesBounds
theorem solution : RankMaximalSelfOfNondegenerate := by
  exact rank_maximal_self_of_eigen first_vanishing_core funEqCore_holds curve_linear_term_unconditional aLinAdj_holds RowTiePKey.keyEig_holds
