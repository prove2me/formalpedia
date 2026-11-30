-- Prove2me | solution 1 for FromPrinted.Consequences.tm_of_colorings
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-05T11:16:29.676465+00:00
-- url     : https://prove2.me/submissions/6e8fed65-2ba2-44c2-80fe-2872de93a410

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_d8.hex_60.Def_FromPrinted_GraphDefs
import Definitions.hex_d9.hex_49.Def_FromPrinted_Count
import Definitions.hex_26.hex_72.Def_FromPrinted_Sets
import Definitions.hex_fe.hex_6b.Def_FromPrinted_Dom
import Definitions.hex_64.hex_1e.Def_Consequences_Main
import Definitions.hex_e9.hex_11.Def_Eight_ViaGrouping_CorGraph
import Definitions.hex_93.hex_7c.Def_Eight_ViaGrouping_CorENP
import Definitions.hex_3c.hex_3c.Def_GraphProblems_Host
import Definitions.hex_be.hex_2d.Def_GraphProblems_SetTM
import Definitions.hex_f8.hex_c5.Def_SplitCount_Sizes
import Definitions.hex_f4.hex_16.Def_GraphProblems_Read
import Definitions.hex_e7.hex_49.Def_GraphProblems_Sets
import Definitions.hex_25.hex_f8.Def_GraphProblems_Color
import Mathlib.Tactic
import Definitions.hex_00.hex_96.Def_FromPrinted_Circuits
import Theorems.hex_6d.hex_57.Thm_CircuitLowerBound_Clause_Ew_polyT
import Theorems.hex_ef.hex_de.Thm_CircuitLowerBound_Clause_Fw_polyT
import Theorems.hex_83.hex_af.Thm_CircuitLowerBound_Clause_bq_polyT
import Theorems.hex_af.hex_1f.Thm_CircuitLowerBound_Clause_bt_polyT
import Theorems.hex_92.hex_4d.Thm_CircuitLowerBound_Clause_cinQ_polyT
import Theorems.hex_89.hex_f6.Thm_CircuitLowerBound_Clause_cinT_polyT
import Theorems.hex_86.hex_59.Thm_CircuitLowerBound_Clause_dSum_polyT
import Theorems.hex_ec.hex_3d.Thm_CircuitLowerBound_Clause_dWire_polyT
import Theorems.hex_8c.hex_f0.Thm_CircuitLowerBound_Clause_fbit_polyT
import Theorems.hex_47.hex_44.Thm_CircuitLowerBound_Clause_fldGate_polyT
import Theorems.hex_f8.hex_62.Thm_CircuitLowerBound_Clause_kb_polyT
import Theorems.hex_74.hex_76.Thm_CircuitLowerBound_Clause_lam_polyT
import Theorems.hex_d2.hex_ec.Thm_CircuitLowerBound_Clause_litI_polyT
import Theorems.hex_9e.hex_3d.Thm_CircuitLowerBound_Clause_nb_polyT
import Theorems.hex_ed.hex_19.Thm_CircuitLowerBound_Clause_offA_polyT
import Theorems.hex_9f.hex_4a.Thm_CircuitLowerBound_Clause_prevW_polyT
import Theorems.hex_15.hex_b1.Thm_CircuitLowerBound_Clause_rb_polyT
import Theorems.hex_d7.hex_cd.Thm_CircuitLowerBound_Clause_selGate_polyT
import Theorems.hex_77.hex_91.Thm_CircuitLowerBound_Clause_szL_polyT
import Theorems.hex_2d.hex_55.Thm_CircuitLowerBound_Clause_tab_polyT
import Theorems.hex_8d.hex_b4.Thm_CircuitLowerBound_Clause_timeBit_polyT
import Theorems.hex_8c.hex_ec.Thm_CircuitLowerBound_Form_rho_polyT
import Theorems.hex_f7.hex_ee.Thm_CircuitLowerBound_Oracle_ns_ans
import Theorems.hex_e4.hex_07.Thm_CircuitLowerBound_Oracle_ns_io
import Theorems.hex_39.hex_00.Thm_CircuitLowerBound_Oracle_ns_sp
import Theorems.hex_9f.hex_66.Thm_CircuitLowerBound_Oracle_one_self
import Theorems.hex_f9.hex_f3.Thm_CircuitLowerBound_Oracle_stk_inl
import Theorems.hex_e3.hex_a1.Thm_CircuitLowerBound_Oracle_stk_inr
import Theorems.hex_53.hex_f4.Thm_CircuitLowerBound_Oracle_upd_ans
import Theorems.hex_08.hex_c3.Thm_CircuitLowerBound_Oracle_upd_io
import Theorems.hex_b7.hex_94.Thm_CircuitLowerBound_Oracle_upd_sp
import Theorems.hex_e9.hex_77.Thm_CircuitLowerBound_Oracle_update_inl
import Theorems.hex_7e.hex_fd.Thm_CircuitLowerBound_Oracle_update_inr
import Theorems.hex_6e.hex_f6.Thm_CircuitLowerBound_Oracle_update_one
import Theorems.hex_7f.hex_6d.Thm_CircuitLowerBound_Parse_decC_polyT
import Theorems.hex_4b.hex_cc.Thm_CircuitLowerBound_Parse_gateOfW_polyT
import Theorems.hex_48.hex_ff.Thm_CircuitLowerBound_Parse_ones_polyT
import Theorems.hex_fa.hex_0a.Thm_CircuitLowerBound_Parse_ones_unary
import Theorems.hex_50.hex_f4.Thm_CircuitLowerBound_Parse_rest_polyT
import Theorems.hex_da.hex_a6.Thm_CircuitLowerBound_Parse_wfB_polyT
import Theorems.hex_6c.hex_8f.Thm_ClauseBound_Alg_CertGridG_D_unary__6c8f65
import Theorems.hex_90.hex_cc.Thm_ClauseBound_Alg_CertGridG_K_unary
import Theorems.hex_4a.hex_07.Thm_ClauseBound_Alg_CertGridG_Nof_unary
import Theorems.hex_f2.hex_d5.Thm_ClauseBound_Alg_CertGridG_a_unary
import Theorems.hex_40.hex_69.Thm_ClauseBound_Alg_CertGridG_b_unary
import Theorems.hex_f0.hex_de.Thm_ClauseBound_Alg_CertGridG_c2_polyT
import Theorems.hex_49.hex_dd.Thm_ClauseBound_Alg_CertGridG_c2_unary
import Theorems.hex_96.hex_1f.Thm_ClauseBound_Alg_CertGridG_chkG_polyT
import Theorems.hex_d0.hex_0e.Thm_ClauseBound_Alg_CertGridG_d_unary
import Theorems.hex_1f.hex_31.Thm_ClauseBound_Alg_CertGridG_h_unary
import Theorems.hex_b8.hex_21.Thm_ClauseBound_Alg_CertGridG_heG_polyT
import Theorems.hex_d2.hex_d3.Thm_ClauseBound_Alg_CertGridG_nMemb_polyT
import Theorems.hex_46.hex_92.Thm_ClauseBound_Alg_CertGridG_nMemb_unary
import Theorems.hex_3f.hex_82.Thm_ClauseBound_Alg_CertGridG_nParts_polyT
import Theorems.hex_9a.hex_ff.Thm_ClauseBound_Alg_CertGridG_nParts_unary
import Theorems.hex_16.hex_86.Thm_ClauseBound_Alg_CertGridG_nRectG_polyT
import Theorems.hex_d0.hex_df.Thm_ClauseBound_Alg_CertGridG_nRectG_unary
import Theorems.hex_9b.hex_1f.Thm_ClauseBound_Alg_CertGridG_nodeG_polyT
import Theorems.hex_2b.hex_a5.Thm_ClauseBound_Alg_CertGridG_p_unary
import Theorems.hex_65.hex_34.Thm_ClauseBound_Alg_CertGridG_rectIxG_polyT
import Theorems.hex_4c.hex_06.Thm_ClauseBound_Alg_CertGridG_sqrt_polyT
import Theorems.hex_3d.hex_67.Thm_ClauseBound_Alg_CertGridG_sqrt_unary
import Theorems.hex_09.hex_6b.Thm_ClauseBound_Alg_CertGridG_thin_polyT
import Theorems.hex_1d.hex_8b.Thm_ClauseBound_Alg_CertGridG_tri_unary
import Theorems.hex_2e.hex_ce.Thm_ClauseBound_Alg_CertGridG_unary_ite
import Theorems.hex_4f.hex_4e.Thm_ClauseBound_Alg_CertGridG_unary_max
import Theorems.hex_a9.hex_03.Thm_ClauseBound_Alg_CertGridG_unary_min
import Theorems.hex_7a.hex_cd.Thm_ClauseBound_Alg_CertGridG_unary_mod
import Theorems.hex_45.hex_29.Thm_ClauseBound_ParityChecks_CertLib_QU_comp
import Theorems.hex_8f.hex_06.Thm_Consequences_ofWord_binary_lt
import Theorems.hex_b9.hex_ae.Thm_CountKSatRate_Cert_polyT_stepCU
import Theorems.hex_c3.hex_75.Thm_Eight_ViaGrouping_restr_polyT
import Theorems.hex_a7.hex_45.Thm_GraphProblems_adjB_polyT
import Theorems.hex_a6.hex_b9.Thm_GraphProblems_blockCl_polyT
import Theorems.hex_7a.hex_62.Thm_GraphProblems_cntN_le
import Theorems.hex_9c.hex_29.Thm_GraphProblems_digit_polyT
import Theorems.hex_a4.hex_a0.Thm_GraphProblems_length_code
import Theorems.hex_ce.hex_c4.Thm_GraphProblems_ones_polyT
import Theorems.hex_01.hex_32.Thm_GraphProblems_posC_polyT
import Theorems.hex_8b.hex_5e.Thm_GraphProblems_rest_polyT
import Theorems.hex_1c.hex_16.Thm_GraphProblems_stAdj
import Theorems.hex_10.hex_d1.Thm_GraphProblems_stColor
import Theorems.hex_e6.hex_8f.Thm_GraphProblems_stMatrixLength
import Theorems.hex_bc.hex_5e.Thm_GraphProblems_tm_of_stepped
import Theorems.hex_01.hex_c7.Thm_Groundwork_DecodeK_clauseDec_polyT
import Theorems.hex_23.hex_71.Thm_Groundwork_Decode_clauseDec_polyT
import Theorems.hex_47.hex_d6.Thm_Groundwork_Decode_slotDec_polyT
import Theorems.hex_41.hex_05.Thm_Groundwork_Decode_width_polyT
import Theorems.hex_5b.hex_3c.Thm_Groundwork_Host_upd_none
import Theorems.hex_c2.hex_4d.Thm_Groundwork_Host_withIO_none
import Theorems.hex_69.hex_76.Thm_Groundwork_Host_withIO_some
import Theorems.hex_31.hex_55.Thm_Groundwork_PB_comp
import Theorems.hex_cc.hex_2e.Thm_Groundwork_PolyT_all
import Theorems.hex_59.hex_74.Thm_Groundwork_PolyT_any
import Theorems.hex_e1.hex_e4.Thm_Groundwork_PolyT_comp
import Theorems.hex_2e.hex_bb.Thm_Groundwork_PolyT_const
import Theorems.hex_87.hex_51.Thm_Groundwork_PolyT_contains
import Theorems.hex_6c.hex_05.Thm_Groundwork_PolyT_count
import Theorems.hex_89.hex_c0.Thm_Groundwork_PolyT_countP
import Theorems.hex_b7.hex_1b.Thm_Groundwork_PolyT_decide_mem
import Theorems.hex_ea.hex_34.Thm_Groundwork_PolyT_dedup
import Theorems.hex_be.hex_1b.Thm_Groundwork_PolyT_div
import Theorems.hex_19.hex_d9.Thm_Groundwork_PolyT_div_pow
import Theorems.hex_fd.hex_6b.Thm_Groundwork_PolyT_dropWhile
import Theorems.hex_c6.hex_24.Thm_Groundwork_PolyT_elem
import Theorems.hex_f6.hex_ab.Thm_Groundwork_PolyT_filter
import Theorems.hex_c4.hex_a6.Thm_Groundwork_PolyT_filterMap
import Theorems.hex_62.hex_e5.Thm_Groundwork_PolyT_flatMap
import Theorems.hex_09.hex_31.Thm_Groundwork_PolyT_fst
import Theorems.hex_df.hex_ff.Thm_Groundwork_PolyT_idxOf
import Theorems.hex_77.hex_da.Thm_Groundwork_PolyT_length
import Theorems.hex_b7.hex_d3.Thm_Groundwork_PolyT_map
import Theorems.hex_36.hex_ba.Thm_Groundwork_PolyT_mod
import Theorems.hex_aa.hex_43.Thm_Groundwork_PolyT_mul
import Theorems.hex_81.hex_72.Thm_Groundwork_PolyT_optionElim
import Theorems.hex_4d.hex_f9.Thm_Groundwork_PolyT_pow_const
import Theorems.hex_85.hex_f5.Thm_Groundwork_PolyT_prodMk
import Theorems.hex_60.hex_b3.Thm_Groundwork_PolyT_product
import Theorems.hex_f6.hex_28.Thm_Groundwork_PolyT_snd
import Theorems.hex_0a.hex_8c.Thm_Groundwork_PolyT_sprod
import Theorems.hex_fa.hex_16.Thm_Groundwork_PolyT_sum
import Theorems.hex_36.hex_72.Thm_Groundwork_PolyT_sumElim
import Theorems.hex_19.hex_1d.Thm_Groundwork_PolyT_takeWhile
import Theorems.hex_21.hex_44.Thm_Groundwork_PolyT_testBit
import Theorems.hex_10.hex_38.Thm_Groundwork_Prog_Count_linkB_polyT
import Theorems.hex_6a.hex_72.Thm_Groundwork_Prog_Count_links_polyT
import Theorems.hex_47.hex_80.Thm_Groundwork_Prog_Count_litAt_polyT
import Theorems.hex_4b.hex_20.Thm_Groundwork_Prog_Count_locals_polyT
import Theorems.hex_b4.hex_ca.Thm_Groundwork_Prog_Count_mu_polyT
import Theorems.hex_f7.hex_0e.Thm_Groundwork_Prog_Count_rows_polyT
import Theorems.hex_dd.hex_8b.Thm_Groundwork_Prog_Count_slotsOf_polyT
import Theorems.hex_75.hex_d5.Thm_Groundwork_Prog_Count_varAt_polyT
import Theorems.hex_b6.hex_87.Thm_Groundwork_Prog_NetE_Pc_polyT
import Theorems.hex_b3.hex_93.Thm_Groundwork_Prog_NetE_betaC_polyT
import Theorems.hex_da.hex_cd.Thm_Groundwork_Prog_NetE_capWord_polyT
import Theorems.hex_1e.hex_93.Thm_Groundwork_Prog_NetE_cap_polyT
import Theorems.hex_1f.hex_c2.Thm_Groundwork_Prog_NetE_col_polyT
import Theorems.hex_79.hex_49.Thm_Groundwork_Prog_NetE_lAt_polyT
import Theorems.hex_10.hex_d3.Thm_Groundwork_Prog_NetE_labOf_polyT
import Theorems.hex_3b.hex_7c.Thm_Groundwork_Prog_NetE_lbLen_polyT
import Theorems.hex_dc.hex_3c.Thm_Groundwork_Prog_NetE_lbLens_polyT
import Theorems.hex_77.hex_13.Thm_Groundwork_Prog_NetE_members_polyT
import Theorems.hex_33.hex_8d.Thm_Groundwork_Prog_NetE_n_polyT
import Theorems.hex_56.hex_ce.Thm_Groundwork_Prog_NetE_prs_polyT
import Theorems.hex_fd.hex_14.Thm_Groundwork_Prog_NetE_stLens_polyT
import Theorems.hex_80.hex_ea.Thm_Groundwork_Prog_NetE_zA_polyT
import Theorems.hex_2a.hex_40.Thm_Groundwork_Prog_NetE_zAt_polyT
import Theorems.hex_76.hex_45.Thm_Groundwork_Prog_NetE_zOf_polyT
import Theorems.hex_b0.hex_2c.Thm_Groundwork_Sparsify_polyT_addP
import Theorems.hex_7b.hex_03.Thm_Groundwork_Sparsify_polyT_canonP
import Theorems.hex_a4.hex_b1.Thm_Groundwork_Sparsify_polyT_greedyP
import Theorems.hex_3e.hex_2d.Thm_Groundwork_Sparsify_polyT_litsOf
import Theorems.hex_58.hex_56.Thm_Groundwork_Sparsify_polyT_minusP
import Theorems.hex_05.hex_42.Thm_Groundwork_Sparsify_polyT_overP
import Theorems.hex_3c.hex_94.Thm_Groundwork_Sparsify_polyT_pickP
import Theorems.hex_96.hex_37.Thm_Groundwork_Sparsify_polyT_redP
import Theorems.hex_b7.hex_fd.Thm_Groundwork_Sparsify_polyT_rootP
import Theorems.hex_ab.hex_e9.Thm_Groundwork_Sparsify_polyT_stepP
import Theorems.hex_6d.hex_ae.Thm_Groundwork_Sparsify_polyT_subP
import Theorems.hex_e6.hex_1a.Thm_Groundwork_Stepped_mapOut_runs
import Theorems.hex_63.hex_93.Thm_Groundwork_TM_beq_LR
import Theorems.hex_70.hex_73.Thm_Groundwork_TM_beq_RL
import Theorems.hex_19.hex_94.Thm_Groundwork_TM_beq_bL
import Theorems.hex_df.hex_01.Thm_Groundwork_TM_beq_bR
import Theorems.hex_e0.hex_f7.Thm_Groundwork_TM_length_mirror
import Theorems.hex_36.hex_f5.Thm_Groundwork_TM_st4_cnt
import Theorems.hex_f8.hex_6c.Thm_Groundwork_TM_st4_src
import Theorems.hex_f3.hex_a3.Thm_Groundwork_TM_st4_t1
import Theorems.hex_74.hex_94.Thm_Groundwork_TM_st4_t2
import Theorems.hex_4b.hex_17.Thm_Groundwork_TM_st_a
import Theorems.hex_68.hex_c2.Thm_Groundwork_TM_st_b
import Theorems.hex_90.hex_2a.Thm_Groundwork_TM_st_cnt
import Theorems.hex_d9.hex_56.Thm_Groundwork_TM_st_main
import Theorems.hex_7c.hex_f2.Thm_Groundwork_TM_upd4_cnt
import Theorems.hex_53.hex_c1.Thm_Groundwork_TM_upd4_src
import Theorems.hex_82.hex_28.Thm_Groundwork_TM_upd4_t1
import Theorems.hex_d2.hex_7d.Thm_Groundwork_TM_upd4_t2
import Theorems.hex_07.hex_ae.Thm_Groundwork_TM_upd_a
import Theorems.hex_88.hex_98.Thm_Groundwork_TM_upd_b
import Theorems.hex_d5.hex_c4.Thm_Groundwork_TM_upd_main
import Theorems.hex_a6.hex_56.Thm_Groundwork_TM_update_withIO
import Theorems.hex_62.hex_b5.Thm_Groundwork_Unary_comp
import Theorems.hex_aa.hex_0a.Thm_Groundwork_block_polyT
import Theorems.hex_33.hex_d3.Thm_Groundwork_digit_polyT
import Theorems.hex_cf.hex_4e.Thm_Groundwork_length_toWord
import Theorems.hex_37.hex_fd.Thm_Groundwork_mem_words
import Theorems.hex_6d.hex_3a.Thm_Groundwork_query0_polyT
import Theorems.hex_ad.hex_2f.Thm_Groundwork_size_bool
import Theorems.hex_55.hex_28.Thm_Groundwork_size_inl
import Theorems.hex_f0.hex_c4.Thm_Groundwork_size_inr
import Theorems.hex_30.hex_8d.Thm_Groundwork_size_int
import Theorems.hex_53.hex_6b.Thm_Groundwork_size_list
import Theorems.hex_6a.hex_ca.Thm_Groundwork_size_nat
import Theorems.hex_c3.hex_ba.Thm_Groundwork_size_none
import Theorems.hex_4a.hex_26.Thm_Groundwork_size_prod
import Theorems.hex_96.hex_2b.Thm_Groundwork_size_some
import Theorems.hex_88.hex_ee.Thm_Groundwork_size_unit
import Theorems.hex_c7.hex_60.Thm_Groundwork_tri_polyT
import Theorems.hex_a4.hex_74.Thm_P2M_Groundwork_PolyT_chunks__bc5b8682856d
import Theorems.hex_c4.hex_6c.Thm_P2M_Groundwork_PolyT_cond__4c673073da15
import Theorems.hex_f7.hex_fc.Thm_P2M_Groundwork_PolyT_cons__3a60f43a3b86
import Theorems.hex_a0.hex_24.Thm_P2M_Groundwork_PolyT_find__e812ffd764ea
import Theorems.hex_fa.hex_04.Thm_P2M_Groundwork_PolyT_id__1c5d0f44cc8f
import Theorems.hex_88.hex_8b.Thm_P2M_Groundwork_PolyT_inl__78f4b62d65a1
import Theorems.hex_79.hex_df.Thm_P2M_Groundwork_PolyT_inr__53ca1f30b2d3
import Theorems.hex_d2.hex_e5.Thm_P2M_Groundwork_PolyT_ite__226169acf219
import Theorems.hex_3f.hex_d1.Thm_P2M_Groundwork_PolyT_log2__935ea318e2e8
import Theorems.hex_7a.hex_a9.Thm_P2M_Groundwork_PolyT_ofWord__0eb069943014
import Theorems.hex_6f.hex_03.Thm_P2M_Groundwork_PolyT_size__c8c8eb1b342f
import Theorems.hex_cc.hex_6e.Thm_P2M_Groundwork_PolyT_some__e6a32bd6af45
import Theorems.hex_dd.hex_b9.Thm_PaddedDescent_F_CertGrid_look_polyT
import Theorems.hex_16.hex_fb.Thm_PaddedDescent_F_CertGrid_nRect_polyT
import Theorems.hex_22.hex_ad.Thm_PaddedDescent_F_CertGrid_nRect_unary
import Theorems.hex_43.hex_d1.Thm_PaddedDescent_F_CertGrid_priceCol_polyT
import Theorems.hex_5a.hex_6e.Thm_PaddedDescent_F_CertGrid_priceRow_polyT
import Theorems.hex_67.hex_27.Thm_PaddedDescent_F_CertGrid_sideCtx_polyT
import Theorems.hex_8e.hex_c1.Thm_PaddedDescent_F_CertNet_Pc2
import Theorems.hex_15.hex_44.Thm_PaddedDescent_F_CertNet_UcU
import Theorems.hex_c6.hex_49.Thm_PaddedDescent_F_CertNet_betaC2
import Theorems.hex_97.hex_7d.Thm_PaddedDescent_F_CertNet_betaCU
import Theorems.hex_a6.hex_80.Thm_PaddedDescent_F_CertNet_capP
import Theorems.hex_c2.hex_7d.Thm_PaddedDescent_F_CertNet_capU
import Theorems.hex_ca.hex_98.Thm_PaddedDescent_F_CertNet_col2
import Theorems.hex_96.hex_1f.Thm_PaddedDescent_F_CertNet_goodB2
import Theorems.hex_24.hex_69.Thm_PaddedDescent_F_CertNet_isOne2
import Theorems.hex_d2.hex_24.Thm_PaddedDescent_F_CertNet_isPsi2
import Theorems.hex_63.hex_3f.Thm_PaddedDescent_F_CertNet_isW2
import Theorems.hex_9a.hex_e9.Thm_PaddedDescent_F_CertNet_lAt2
import Theorems.hex_1f.hex_18.Thm_PaddedDescent_F_CertNet_labOf2
import Theorems.hex_ee.hex_7c.Thm_PaddedDescent_F_CertNet_lbLen2
import Theorems.hex_e3.hex_2e.Thm_PaddedDescent_F_CertNet_lbLens2
import Theorems.hex_e7.hex_51.Thm_PaddedDescent_F_CertNet_look_polyT
import Theorems.hex_76.hex_1c.Thm_PaddedDescent_F_CertNet_members2
import Theorems.hex_9c.hex_7f.Thm_PaddedDescent_F_CertNet_nLab2
import Theorems.hex_c1.hex_ce.Thm_PaddedDescent_F_CertNet_nP
import Theorems.hex_fb.hex_47.Thm_PaddedDescent_F_CertNet_nStates2
import Theorems.hex_4b.hex_09.Thm_PaddedDescent_F_CertNet_nU
import Theorems.hex_4c.hex_13.Thm_PaddedDescent_F_CertNet_prs2
import Theorems.hex_36.hex_be.Thm_PaddedDescent_F_CertNet_qF2
import Theorems.hex_c7.hex_fa.Thm_PaddedDescent_F_CertNet_qP12
import Theorems.hex_87.hex_a0.Thm_PaddedDescent_F_CertNet_qP22
import Theorems.hex_be.hex_6e.Thm_PaddedDescent_F_CertNet_qW2
import Theorems.hex_8f.hex_f2.Thm_PaddedDescent_F_CertNet_rowSumU
import Theorems.hex_09.hex_e7.Thm_PaddedDescent_F_CertNet_stLenU
import Theorems.hex_3d.hex_97.Thm_PaddedDescent_F_CertNet_stLens2
import Theorems.hex_a8.hex_ab.Thm_PaddedDescent_F_CertNet_validB2
import Theorems.hex_2c.hex_8e.Thm_PaddedDescent_F_CertNet_zA2
import Theorems.hex_48.hex_51.Thm_PaddedDescent_F_CertNet_zAt2
import Theorems.hex_fc.hex_a0.Thm_PaddedDescent_F_CertNet_zOf2
import Theorems.hex_56.hex_23.Thm_PaddedDescent_F_CertSide_botF2
import Theorems.hex_28.hex_fd.Thm_PaddedDescent_F_CertSide_c2P
import Theorems.hex_6b.hex_db.Thm_PaddedDescent_F_CertSide_c2U
import Theorems.hex_54.hex_49.Thm_PaddedDescent_F_CertSide_cutF2
import Theorems.hex_4a.hex_cf.Thm_PaddedDescent_F_CertSide_he2
import Theorems.hex_e9.hex_f3.Thm_PaddedDescent_F_CertSide_itemF2
import Theorems.hex_11.hex_b8.Thm_PaddedDescent_F_CertSide_look2
import Theorems.hex_b6.hex_76.Thm_PaddedDescent_F_CertSide_node2
import Theorems.hex_58.hex_7a.Thm_PaddedDescent_F_CertSide_rectDig2
import Theorems.hex_4e.hex_ae.Thm_PaddedDescent_F_CertSide_rectIx2
import Theorems.hex_77.hex_ee.Thm_PaddedDescent_F_CertSide_rectLen2
import Theorems.hex_d0.hex_4e.Thm_PaddedDescent_F_CertSide_sideChk2
import Theorems.hex_9a.hex_60.Thm_PaddedDescent_F_CertSide_sideChunk2
import Theorems.hex_4f.hex_bb.Thm_PaddedDescent_F_CertSide_sideEdges2
import Theorems.hex_a5.hex_1d.Thm_PaddedDescent_F_CertSide_sideLabels2
import Theorems.hex_aa.hex_c3.Thm_PaddedDescent_F_CertTop_betaOf_unary
import Theorems.hex_a9.hex_40.Thm_PaddedDescent_F_CertTop_capOf_unary
import Theorems.hex_4c.hex_e3.Thm_PaddedDescent_F_CertTop_depthOf_unary
import Theorems.hex_c9.hex_06.Thm_PaddedDescent_F_CertTop_gU_polyT
import Theorems.hex_9e.hex_3e.Thm_PaddedDescent_F_CertTop_layersOf_unary
import Theorems.hex_3d.hex_ce.Thm_PaddedDescent_F_CertTop_mulU_polyT
import Theorems.hex_13.hex_50.Thm_PaddedDescent_F_CertTop_polyT_pickKU
import Theorems.hex_e6.hex_44.Thm_PaddedDescent_F_CertTop_polyT_stepKU
import Theorems.hex_a9.hex_e1.Thm_PaddedDescent_F_CertTop_polyT_theta
import Theorems.hex_5c.hex_16.Thm_PaddedDescent_F_CertTop_sOf_polyT
import Theorems.hex_2f.hex_35.Thm_PaddedDescent_F_CertTop_sOf_unary
import Theorems.hex_1e.hex_b4.Thm_PaddedDescent_F_CertTop_sqU_polyT
import Theorems.hex_14.hex_ea.Thm_PaddedDescent_F_CertTop_tauOf_unary
import Theorems.hex_07.hex_d5.Thm_PaddedDescent_F_CertTop_two_pow_betaOf_unary
import Theorems.hex_b8.hex_f9.Thm_PaddedDescent_F_Mark_Cert_adm_polyT
import Theorems.hex_c6.hex_81.Thm_PaddedDescent_F_Mark_Cert_clAt_polyT
import Theorems.hex_c3.hex_cd.Thm_PaddedDescent_F_Mark_Cert_cls_polyT
import Theorems.hex_00.hex_27.Thm_PaddedDescent_F_Mark_Cert_enc_polyT
import Theorems.hex_39.hex_59.Thm_PaddedDescent_F_Mark_Cert_linkB_polyT
import Theorems.hex_5a.hex_ff.Thm_PaddedDescent_F_Mark_Cert_mW1_polyT
import Theorems.hex_93.hex_44.Thm_PaddedDescent_F_Mark_Cert_mW2_polyT
import Theorems.hex_ba.hex_4e.Thm_PaddedDescent_F_Mark_Cert_mW2l_polyT
import Theorems.hex_f6.hex_9b.Thm_PaddedDescent_F_Mark_Cert_mW3_polyT
import Theorems.hex_2e.hex_47.Thm_PaddedDescent_F_Mark_Cert_mW4_polyT
import Theorems.hex_3e.hex_23.Thm_PaddedDescent_F_Mark_Cert_mW_polyT
import Theorems.hex_b4.hex_cf.Thm_PaddedDescent_F_Mark_Cert_mWs_polyT
import Theorems.hex_d1.hex_c6.Thm_PaddedDescent_F_Mark_Cert_mark_polyT
import Theorems.hex_e6.hex_94.Thm_PaddedDescent_F_Mark_Cert_mcap_unary
import Theorems.hex_fb.hex_ea.Thm_PaddedDescent_F_Mark_Cert_mlab_polyT
import Theorems.hex_a8.hex_ed.Thm_PaddedDescent_F_Mark_Cert_mu_polyT
import Theorems.hex_08.hex_94.Thm_PaddedDescent_F_Mark_Cert_mu_unary
import Theorems.hex_81.hex_83.Thm_PaddedDescent_F_Mark_Cert_ownB_polyT
import Theorems.hex_dc.hex_14.Thm_PaddedDescent_F_Mark_Cert_qv_polyT
import Theorems.hex_9c.hex_fc.Thm_PaddedDescent_F_Mark_Cert_qv_unary
import Theorems.hex_1d.hex_37.Thm_PaddedDescent_F_Mark_Cert_sign_polyT
import Theorems.hex_9b.hex_20.Thm_PaddedDescent_F_Mark_Cert_str_polyT
import Theorems.hex_58.hex_02.Thm_PaddedDescent_F_Mark_Cert_tchB_polyT
import Theorems.hex_54.hex_c5.Thm_PaddedDescent_F_Mark_Cert_tch_polyT
import Theorems.hex_9f.hex_86.Thm_PaddedDescent_F_Mark_Cert_tst_polyT
import Theorems.hex_19.hex_98.Thm_PaddedDescent_F_cap_polyT
import Theorems.hex_61.hex_bc.Thm_QueryMachines_QueryMachine_close_bind
import Theorems.hex_12.hex_c1.Thm_QueryMachines_QueryMachine_close_both
import Theorems.hex_35.hex_c8.Thm_QueryMachines_QueryMachine_close_branch
import Theorems.hex_de.hex_be.Thm_QueryMachines_QueryMachine_close_const
import Theorems.hex_87.hex_71.Thm_QueryMachines_QueryMachine_close_foldRange
import Theorems.hex_73.hex_a7.Thm_QueryMachines_QueryMachine_close_foldWhile
import Theorems.hex_b0.hex_35.Thm_QueryMachines_QueryMachine_close_gated
import Theorems.hex_88.hex_da.Thm_QueryMachines_QueryMachine_close_ite
import Theorems.hex_18.hex_5e.Thm_QueryMachines_QueryMachine_close_lift
import Theorems.hex_e2.hex_21.Thm_QueryMachines_QueryMachine_close_mapAsk
import Theorems.hex_ac.hex_74.Thm_QueryMachines_QueryMachine_close_mapIn
import Theorems.hex_81.hex_ff.Thm_QueryMachines_QueryMachine_close_mapOut
import Theorems.hex_65.hex_91.Thm_QueryMachines_QueryMachine_close_optBind
import Theorems.hex_10.hex_54.Thm_QueryMachines_QueryMachine_close_prodRange
import Theorems.hex_8c.hex_24.Thm_QueryMachines_QueryMachine_close_query
import Theorems.hex_bd.hex_86.Thm_QueryMachines_QueryMachine_close_subst
import Theorems.hex_06.hex_b8.Thm_QueryMachines_QueryMachine_close_sumRange
import Theorems.hex_db.hex_ad.Thm_SplitCount_cntN_le
import Theorems.hex_9e.hex_d1.Thm_UniformInK_CertSparsify_polyT_heartsL
import Theorems.hex_1f.hex_b1.Thm_UniformInK_CertSparsify_polyT_pickL
import Theorems.hex_36.hex_32.Thm_UniformInK_CertSparsify_polyT_tryL
import Theorems.hex_7c.hex_f9.Thm_WidthK_Prog_polyT_heartsP
import Theorems.hex_bc.hex_a4.Thm_WidthK_Prog_polyT_maskP
import Theorems.hex_90.hex_57.Thm_WidthK_Prog_polyT_pickK
import Theorems.hex_00.hex_1a.Thm_WidthK_Prog_polyT_stepK
import Theorems.hex_51.hex_6a.Thm_WidthK_Prog_polyT_tryT
attribute [local fun_prop] CircuitLowerBound.Clause.Ew_polyT
attribute [local fun_prop] CircuitLowerBound.Clause.Fw_polyT
attribute [local fun_prop] CircuitLowerBound.Clause.bq_polyT
attribute [local fun_prop] CircuitLowerBound.Clause.bt_polyT
attribute [local fun_prop] CircuitLowerBound.Clause.cinQ_polyT
attribute [local fun_prop] CircuitLowerBound.Clause.cinT_polyT
attribute [local fun_prop] CircuitLowerBound.Clause.dSum_polyT
attribute [local fun_prop] CircuitLowerBound.Clause.dWire_polyT
attribute [local fun_prop] CircuitLowerBound.Clause.fbit_polyT
attribute [local fun_prop] CircuitLowerBound.Clause.fldGate_polyT
attribute [local fun_prop] CircuitLowerBound.Clause.kb_polyT
attribute [local fun_prop] CircuitLowerBound.Clause.lam_polyT
attribute [local fun_prop] CircuitLowerBound.Clause.litI_polyT
attribute [local fun_prop] CircuitLowerBound.Clause.nb_polyT
attribute [local fun_prop] CircuitLowerBound.Clause.offA_polyT
attribute [local fun_prop] CircuitLowerBound.Clause.prevW_polyT
attribute [local fun_prop] CircuitLowerBound.Clause.rb_polyT
attribute [local fun_prop] CircuitLowerBound.Clause.selGate_polyT
attribute [local fun_prop] CircuitLowerBound.Clause.szL_polyT
attribute [local fun_prop] CircuitLowerBound.Clause.tab_polyT
attribute [local fun_prop] CircuitLowerBound.Clause.timeBit_polyT
attribute [local fun_prop] CircuitLowerBound.Form.rho_polyT
attribute [local fun_prop] CircuitLowerBound.Parse.decC_polyT
attribute [local fun_prop] CircuitLowerBound.Parse.gateOfW_polyT
attribute [local fun_prop] CircuitLowerBound.Parse.ones_polyT
attribute [local fun_prop] CircuitLowerBound.Parse.ones_unary
attribute [local fun_prop] CircuitLowerBound.Parse.rest_polyT
attribute [local fun_prop] CircuitLowerBound.Parse.wfB_polyT
attribute [local fun_prop] ClauseBound.Alg.CertGridG.D_unary
attribute [local fun_prop] ClauseBound.Alg.CertGridG.K_unary
attribute [local fun_prop] ClauseBound.Alg.CertGridG.Nof_unary
attribute [local fun_prop] ClauseBound.Alg.CertGridG.a_unary
attribute [local fun_prop] ClauseBound.Alg.CertGridG.b_unary
attribute [local fun_prop] ClauseBound.Alg.CertGridG.c2_polyT
attribute [local fun_prop] ClauseBound.Alg.CertGridG.c2_unary
attribute [local fun_prop] ClauseBound.Alg.CertGridG.chkG_polyT
attribute [local fun_prop] ClauseBound.Alg.CertGridG.d_unary
attribute [local fun_prop] ClauseBound.Alg.CertGridG.h_unary
attribute [local fun_prop] ClauseBound.Alg.CertGridG.heG_polyT
attribute [local fun_prop] ClauseBound.Alg.CertGridG.nMemb_polyT
attribute [local fun_prop] ClauseBound.Alg.CertGridG.nMemb_unary
attribute [local fun_prop] ClauseBound.Alg.CertGridG.nParts_polyT
attribute [local fun_prop] ClauseBound.Alg.CertGridG.nParts_unary
attribute [local fun_prop] ClauseBound.Alg.CertGridG.nRectG_polyT
attribute [local fun_prop] ClauseBound.Alg.CertGridG.nRectG_unary
attribute [local fun_prop] ClauseBound.Alg.CertGridG.nodeG_polyT
attribute [local fun_prop] ClauseBound.Alg.CertGridG.p_unary
attribute [local fun_prop] ClauseBound.Alg.CertGridG.rectIxG_polyT
attribute [local fun_prop] ClauseBound.Alg.CertGridG.sqrt_polyT
attribute [local fun_prop] ClauseBound.Alg.CertGridG.sqrt_unary
attribute [local fun_prop] ClauseBound.Alg.CertGridG.thin_polyT
attribute [local fun_prop] ClauseBound.Alg.CertGridG.tri_unary
attribute [local fun_prop] ClauseBound.Alg.CertGridG.unary_ite
attribute [local fun_prop] ClauseBound.Alg.CertGridG.unary_max
attribute [local fun_prop] ClauseBound.Alg.CertGridG.unary_min
attribute [local fun_prop] ClauseBound.Alg.CertGridG.unary_mod
attribute [local fun_prop] CountKSatRate.Cert.polyT_stepCU
attribute [local fun_prop] Eight.ViaGrouping.restr_polyT
attribute [local fun_prop] GraphProblems.adjB_polyT
attribute [local fun_prop] GraphProblems.blockCl_polyT
attribute [local fun_prop] GraphProblems.digit_polyT
attribute [local fun_prop] GraphProblems.ones_polyT
attribute [local fun_prop] GraphProblems.posC_polyT
attribute [local fun_prop] GraphProblems.rest_polyT
attribute [local fun_prop] Groundwork.Decode.clauseDec_polyT
attribute [local fun_prop] Groundwork.Decode.slotDec_polyT
attribute [local fun_prop] Groundwork.Decode.width_polyT
attribute [local fun_prop] Groundwork.DecodeK.clauseDec_polyT
attribute [local fun_prop] Groundwork.PolyT.all
attribute [local fun_prop] Groundwork.PolyT.any
attribute [local fun_prop] Groundwork.PolyT.comp
attribute [local fun_prop] Groundwork.PolyT.const
attribute [local fun_prop] Groundwork.PolyT.contains
attribute [local fun_prop] Groundwork.PolyT.count
attribute [local fun_prop] Groundwork.PolyT.countP
attribute [local fun_prop] Groundwork.PolyT.decide_mem
attribute [local fun_prop] Groundwork.PolyT.dedup
attribute [local fun_prop] Groundwork.PolyT.div
attribute [local fun_prop] Groundwork.PolyT.div_pow
attribute [local fun_prop] Groundwork.PolyT.dropWhile
attribute [local fun_prop] Groundwork.PolyT.elem
attribute [local fun_prop] Groundwork.PolyT.filter
attribute [local fun_prop] Groundwork.PolyT.filterMap
attribute [local fun_prop] Groundwork.PolyT.flatMap
attribute [local fun_prop] Groundwork.PolyT.fst
attribute [local fun_prop] Groundwork.PolyT.idxOf
attribute [local fun_prop] Groundwork.PolyT.length
attribute [local fun_prop] Groundwork.PolyT.map
attribute [local fun_prop] Groundwork.PolyT.mod
attribute [local fun_prop] Groundwork.PolyT.mul
attribute [local fun_prop] Groundwork.PolyT.optionElim
attribute [local fun_prop] Groundwork.PolyT.pow_const
attribute [local fun_prop] Groundwork.PolyT.prodMk
attribute [local fun_prop] Groundwork.PolyT.product
attribute [local fun_prop] Groundwork.PolyT.snd
attribute [local fun_prop] Groundwork.PolyT.sprod
attribute [local fun_prop] Groundwork.PolyT.sum
attribute [local fun_prop] Groundwork.PolyT.sumElim
attribute [local fun_prop] Groundwork.PolyT.takeWhile
attribute [local fun_prop] Groundwork.PolyT.testBit
attribute [local fun_prop] Groundwork.Prog.Count.linkB_polyT
attribute [local fun_prop] Groundwork.Prog.Count.links_polyT
attribute [local fun_prop] Groundwork.Prog.Count.litAt_polyT
attribute [local fun_prop] Groundwork.Prog.Count.locals_polyT
attribute [local fun_prop] Groundwork.Prog.Count.mu_polyT
attribute [local fun_prop] Groundwork.Prog.Count.rows_polyT
attribute [local fun_prop] Groundwork.Prog.Count.slotsOf_polyT
attribute [local fun_prop] Groundwork.Prog.Count.varAt_polyT
attribute [local fun_prop] Groundwork.Prog.NetE.Pc_polyT
attribute [local fun_prop] Groundwork.Prog.NetE.betaC_polyT
attribute [local fun_prop] Groundwork.Prog.NetE.capWord_polyT
attribute [local fun_prop] Groundwork.Prog.NetE.cap_polyT
attribute [local fun_prop] Groundwork.Prog.NetE.col_polyT
attribute [local fun_prop] Groundwork.Prog.NetE.lAt_polyT
attribute [local fun_prop] Groundwork.Prog.NetE.labOf_polyT
attribute [local fun_prop] Groundwork.Prog.NetE.lbLen_polyT
attribute [local fun_prop] Groundwork.Prog.NetE.lbLens_polyT
attribute [local fun_prop] Groundwork.Prog.NetE.members_polyT
attribute [local fun_prop] Groundwork.Prog.NetE.n_polyT
attribute [local fun_prop] Groundwork.Prog.NetE.prs_polyT
attribute [local fun_prop] Groundwork.Prog.NetE.stLens_polyT
attribute [local fun_prop] Groundwork.Prog.NetE.zA_polyT
attribute [local fun_prop] Groundwork.Prog.NetE.zAt_polyT
attribute [local fun_prop] Groundwork.Prog.NetE.zOf_polyT
attribute [local fun_prop] Groundwork.Sparsify.polyT_addP
attribute [local fun_prop] Groundwork.Sparsify.polyT_canonP
attribute [local fun_prop] Groundwork.Sparsify.polyT_greedyP
attribute [local fun_prop] Groundwork.Sparsify.polyT_litsOf
attribute [local fun_prop] Groundwork.Sparsify.polyT_minusP
attribute [local fun_prop] Groundwork.Sparsify.polyT_overP
attribute [local fun_prop] Groundwork.Sparsify.polyT_pickP
attribute [local fun_prop] Groundwork.Sparsify.polyT_redP
attribute [local fun_prop] Groundwork.Sparsify.polyT_rootP
attribute [local fun_prop] Groundwork.Sparsify.polyT_stepP
attribute [local fun_prop] Groundwork.Sparsify.polyT_subP
attribute [local fun_prop] Groundwork.block_polyT
attribute [local fun_prop] Groundwork.digit_polyT
attribute [local fun_prop] Groundwork.query0_polyT
attribute [local fun_prop] Groundwork.tri_polyT
attribute [local fun_prop] P2M_Groundwork_PolyT_chunks__bc5b8682856d
attribute [local fun_prop] P2M_Groundwork_PolyT_cond__4c673073da15
attribute [local fun_prop] P2M_Groundwork_PolyT_cons__3a60f43a3b86
attribute [local fun_prop] P2M_Groundwork_PolyT_find__e812ffd764ea
attribute [local fun_prop] P2M_Groundwork_PolyT_id__1c5d0f44cc8f
attribute [local fun_prop] P2M_Groundwork_PolyT_inl__78f4b62d65a1
attribute [local fun_prop] P2M_Groundwork_PolyT_inr__53ca1f30b2d3
attribute [local fun_prop] P2M_Groundwork_PolyT_ite__226169acf219
attribute [local fun_prop] P2M_Groundwork_PolyT_log2__935ea318e2e8
attribute [local fun_prop] P2M_Groundwork_PolyT_ofWord__0eb069943014
attribute [local fun_prop] P2M_Groundwork_PolyT_size__c8c8eb1b342f
attribute [local fun_prop] P2M_Groundwork_PolyT_some__e6a32bd6af45
attribute [local fun_prop] PaddedDescent.F.CertGrid.look_polyT
attribute [local fun_prop] PaddedDescent.F.CertGrid.nRect_polyT
attribute [local fun_prop] PaddedDescent.F.CertGrid.nRect_unary
attribute [local fun_prop] PaddedDescent.F.CertGrid.priceCol_polyT
attribute [local fun_prop] PaddedDescent.F.CertGrid.priceRow_polyT
attribute [local fun_prop] PaddedDescent.F.CertGrid.sideCtx_polyT
attribute [local fun_prop] PaddedDescent.F.CertNet.Pc2
attribute [local fun_prop] PaddedDescent.F.CertNet.UcU
attribute [local fun_prop] PaddedDescent.F.CertNet.betaC2
attribute [local fun_prop] PaddedDescent.F.CertNet.betaCU
attribute [local fun_prop] PaddedDescent.F.CertNet.capP
attribute [local fun_prop] PaddedDescent.F.CertNet.capU
attribute [local fun_prop] PaddedDescent.F.CertNet.col2
attribute [local fun_prop] PaddedDescent.F.CertNet.goodB2
attribute [local fun_prop] PaddedDescent.F.CertNet.isOne2
attribute [local fun_prop] PaddedDescent.F.CertNet.isPsi2
attribute [local fun_prop] PaddedDescent.F.CertNet.isW2
attribute [local fun_prop] PaddedDescent.F.CertNet.lAt2
attribute [local fun_prop] PaddedDescent.F.CertNet.labOf2
attribute [local fun_prop] PaddedDescent.F.CertNet.lbLen2
attribute [local fun_prop] PaddedDescent.F.CertNet.lbLens2
attribute [local fun_prop] PaddedDescent.F.CertNet.look_polyT
attribute [local fun_prop] PaddedDescent.F.CertNet.members2
attribute [local fun_prop] PaddedDescent.F.CertNet.nLab2
attribute [local fun_prop] PaddedDescent.F.CertNet.nP
attribute [local fun_prop] PaddedDescent.F.CertNet.nStates2
attribute [local fun_prop] PaddedDescent.F.CertNet.nU
attribute [local fun_prop] PaddedDescent.F.CertNet.prs2
attribute [local fun_prop] PaddedDescent.F.CertNet.qF2
attribute [local fun_prop] PaddedDescent.F.CertNet.qP12
attribute [local fun_prop] PaddedDescent.F.CertNet.qP22
attribute [local fun_prop] PaddedDescent.F.CertNet.qW2
attribute [local fun_prop] PaddedDescent.F.CertNet.rowSumU
attribute [local fun_prop] PaddedDescent.F.CertNet.stLenU
attribute [local fun_prop] PaddedDescent.F.CertNet.stLens2
attribute [local fun_prop] PaddedDescent.F.CertNet.validB2
attribute [local fun_prop] PaddedDescent.F.CertNet.zA2
attribute [local fun_prop] PaddedDescent.F.CertNet.zAt2
attribute [local fun_prop] PaddedDescent.F.CertNet.zOf2
attribute [local fun_prop] PaddedDescent.F.CertSide.botF2
attribute [local fun_prop] PaddedDescent.F.CertSide.c2P
attribute [local fun_prop] PaddedDescent.F.CertSide.c2U
attribute [local fun_prop] PaddedDescent.F.CertSide.cutF2
attribute [local fun_prop] PaddedDescent.F.CertSide.he2
attribute [local fun_prop] PaddedDescent.F.CertSide.itemF2
attribute [local fun_prop] PaddedDescent.F.CertSide.look2
attribute [local fun_prop] PaddedDescent.F.CertSide.node2
attribute [local fun_prop] PaddedDescent.F.CertSide.rectDig2
attribute [local fun_prop] PaddedDescent.F.CertSide.rectIx2
attribute [local fun_prop] PaddedDescent.F.CertSide.rectLen2
attribute [local fun_prop] PaddedDescent.F.CertSide.sideChk2
attribute [local fun_prop] PaddedDescent.F.CertSide.sideChunk2
attribute [local fun_prop] PaddedDescent.F.CertSide.sideEdges2
attribute [local fun_prop] PaddedDescent.F.CertSide.sideLabels2
attribute [local fun_prop] PaddedDescent.F.CertTop.betaOf_unary
attribute [local fun_prop] PaddedDescent.F.CertTop.capOf_unary
attribute [local fun_prop] PaddedDescent.F.CertTop.depthOf_unary
attribute [local fun_prop] PaddedDescent.F.CertTop.gU_polyT
attribute [local fun_prop] PaddedDescent.F.CertTop.layersOf_unary
attribute [local fun_prop] PaddedDescent.F.CertTop.mulU_polyT
attribute [local fun_prop] PaddedDescent.F.CertTop.polyT_pickKU
attribute [local fun_prop] PaddedDescent.F.CertTop.polyT_stepKU
attribute [local fun_prop] PaddedDescent.F.CertTop.polyT_theta
attribute [local fun_prop] PaddedDescent.F.CertTop.sOf_polyT
attribute [local fun_prop] PaddedDescent.F.CertTop.sOf_unary
attribute [local fun_prop] PaddedDescent.F.CertTop.sqU_polyT
attribute [local fun_prop] PaddedDescent.F.CertTop.tauOf_unary
attribute [local fun_prop] PaddedDescent.F.CertTop.two_pow_betaOf_unary
attribute [local fun_prop] PaddedDescent.F.Mark.Cert.adm_polyT
attribute [local fun_prop] PaddedDescent.F.Mark.Cert.clAt_polyT
attribute [local fun_prop] PaddedDescent.F.Mark.Cert.cls_polyT
attribute [local fun_prop] PaddedDescent.F.Mark.Cert.enc_polyT
attribute [local fun_prop] PaddedDescent.F.Mark.Cert.linkB_polyT
attribute [local fun_prop] PaddedDescent.F.Mark.Cert.mW1_polyT
attribute [local fun_prop] PaddedDescent.F.Mark.Cert.mW2_polyT
attribute [local fun_prop] PaddedDescent.F.Mark.Cert.mW2l_polyT
attribute [local fun_prop] PaddedDescent.F.Mark.Cert.mW3_polyT
attribute [local fun_prop] PaddedDescent.F.Mark.Cert.mW4_polyT
attribute [local fun_prop] PaddedDescent.F.Mark.Cert.mW_polyT
attribute [local fun_prop] PaddedDescent.F.Mark.Cert.mWs_polyT
attribute [local fun_prop] PaddedDescent.F.Mark.Cert.mark_polyT
attribute [local fun_prop] PaddedDescent.F.Mark.Cert.mcap_unary
attribute [local fun_prop] PaddedDescent.F.Mark.Cert.mlab_polyT
attribute [local fun_prop] PaddedDescent.F.Mark.Cert.mu_polyT
attribute [local fun_prop] PaddedDescent.F.Mark.Cert.mu_unary
attribute [local fun_prop] PaddedDescent.F.Mark.Cert.ownB_polyT
attribute [local fun_prop] PaddedDescent.F.Mark.Cert.qv_polyT
attribute [local fun_prop] PaddedDescent.F.Mark.Cert.qv_unary
attribute [local fun_prop] PaddedDescent.F.Mark.Cert.sign_polyT
attribute [local fun_prop] PaddedDescent.F.Mark.Cert.str_polyT
attribute [local fun_prop] PaddedDescent.F.Mark.Cert.tchB_polyT
attribute [local fun_prop] PaddedDescent.F.Mark.Cert.tch_polyT
attribute [local fun_prop] PaddedDescent.F.Mark.Cert.tst_polyT
attribute [local fun_prop] PaddedDescent.F.cap_polyT
attribute [local fun_prop] UniformInK.CertSparsify.polyT_heartsL
attribute [local fun_prop] UniformInK.CertSparsify.polyT_pickL
attribute [local fun_prop] UniformInK.CertSparsify.polyT_tryL
attribute [local fun_prop] WidthK.Prog.polyT_heartsP
attribute [local fun_prop] WidthK.Prog.polyT_maskP
attribute [local fun_prop] WidthK.Prog.polyT_pickK
attribute [local fun_prop] WidthK.Prog.polyT_stepK
attribute [local fun_prop] WidthK.Prog.polyT_tryT
attribute [local simp] CircuitLowerBound.Oracle.ns_ans
attribute [local simp] CircuitLowerBound.Oracle.ns_io
attribute [local simp] CircuitLowerBound.Oracle.ns_sp
attribute [local simp] CircuitLowerBound.Oracle.one_self
attribute [local simp] CircuitLowerBound.Oracle.stk_inl
attribute [local simp] CircuitLowerBound.Oracle.stk_inr
attribute [local simp] CircuitLowerBound.Oracle.upd_ans
attribute [local simp] CircuitLowerBound.Oracle.upd_io
attribute [local simp] CircuitLowerBound.Oracle.upd_sp
attribute [local simp] CircuitLowerBound.Oracle.update_inl
attribute [local simp] CircuitLowerBound.Oracle.update_inr
attribute [local simp] CircuitLowerBound.Oracle.update_one
attribute [local simp] Groundwork.Host.upd_none
attribute [local simp] Groundwork.Host.withIO_none
attribute [local simp] Groundwork.Host.withIO_some
attribute [local simp] Groundwork.TM.beq_LR
attribute [local simp] Groundwork.TM.beq_RL
attribute [local simp] Groundwork.TM.beq_bL
attribute [local simp] Groundwork.TM.beq_bR
attribute [local simp] Groundwork.TM.length_mirror
attribute [local simp] Groundwork.TM.st4_cnt
attribute [local simp] Groundwork.TM.st4_src
attribute [local simp] Groundwork.TM.st4_t1
attribute [local simp] Groundwork.TM.st4_t2
attribute [local simp] Groundwork.TM.st_a
attribute [local simp] Groundwork.TM.st_b
attribute [local simp] Groundwork.TM.st_cnt
attribute [local simp] Groundwork.TM.st_main
attribute [local simp] Groundwork.TM.upd4_cnt
attribute [local simp] Groundwork.TM.upd4_src
attribute [local simp] Groundwork.TM.upd4_t1
attribute [local simp] Groundwork.TM.upd4_t2
attribute [local simp] Groundwork.TM.upd_a
attribute [local simp] Groundwork.TM.upd_b
attribute [local simp] Groundwork.TM.upd_main
attribute [local simp] Groundwork.TM.update_withIO
attribute [local simp] Groundwork.length_toWord
attribute [local simp] Groundwork.mem_words
attribute [local simp] Groundwork.size_bool
attribute [local simp] Groundwork.size_inl
attribute [local simp] Groundwork.size_inr
attribute [local simp] Groundwork.size_int
attribute [local simp] Groundwork.size_list
attribute [local simp] Groundwork.size_nat
attribute [local simp] Groundwork.size_none
attribute [local simp] Groundwork.size_prod
attribute [local simp] Groundwork.size_some
attribute [local simp] Groundwork.size_unit
attribute [local simp] QueryMachines.QueryMachine.close_bind
attribute [local simp] QueryMachines.QueryMachine.close_both
attribute [local simp] QueryMachines.QueryMachine.close_branch
attribute [local simp] QueryMachines.QueryMachine.close_const
attribute [local simp] QueryMachines.QueryMachine.close_foldRange
attribute [local simp] QueryMachines.QueryMachine.close_foldWhile
attribute [local simp] QueryMachines.QueryMachine.close_gated
attribute [local simp] QueryMachines.QueryMachine.close_ite
attribute [local simp] QueryMachines.QueryMachine.close_lift
attribute [local simp] QueryMachines.QueryMachine.close_mapAsk
attribute [local simp] QueryMachines.QueryMachine.close_mapIn
attribute [local simp] QueryMachines.QueryMachine.close_mapOut
attribute [local simp] QueryMachines.QueryMachine.close_optBind
attribute [local simp] QueryMachines.QueryMachine.close_prodRange
attribute [local simp] QueryMachines.QueryMachine.close_query
attribute [local simp] QueryMachines.QueryMachine.close_subst
attribute [local simp] QueryMachines.QueryMachine.close_sumRange



set_option autoImplicit false
section
section
open Consequences
open FromPrinted FromPrinted.Consequences
open Groundwork Groundwork.Prog CountKSat GraphProblems Paper Eight Eight.ViaGrouping FromPrinted.SplitCount Turing
namespace FromPrinted.Consequences
theorem _root_.solution (hCol : StColoringsCounted) (k : ℕ) (hk : 3 ≤ k) {δ : ℝ} (hδ : 0 < δ) (post : ℕ → List Bool) (hpost : PolyT post) :
    ∃ (M : TM2ComputableAux Bool Bool) (C : ℕ), (∀ i, Finite (M.tm.Γ i)) ∧ ∀ (n : ℕ) (G : SimpleGraph (Fin n)),
      Outputs M (code G) (post (numColorings G k)) ⌊(C : ℝ) * (2 : ℝ) ^ (δ * n)⌋₊ := by
  obtain ⟨ℓ, τ, c, ⟨hI⟩, h⟩ := hCol k hk (δ / 2) (by positivity)
  have hp : PolyT fun x : List Bool => post (ofWord x) := PolyT.comp hpost (by fun_prop)
  have := IsPolyT.mapOut (M := Stepped.mapIn (readC k) (ENGINEsplit (max k 2) ℓ τ)) hp
  obtain ⟨M, C, hfin, hM⟩ := tm_of_stepped (Stepped.mapOut (Stepped.mapIn (readC k) (ENGINEsplit (max k 2) ℓ τ)) fun x => post (ofWord x))
    (ι := (n : ℕ) × SimpleGraph (Fin n)) (fun x => code x.2) (fun x => post (numColorings x.2 k)) (fun x => x.1) hδ c 1 2
    (fun x => by
      obtain ⟨n, G⟩ := x
      simp only [length_code stMatrixLength]
      nlinarith)
    (fun x => by
      obtain ⟨n, G⟩ := x
      obtain ⟨T, hr, hT⟩ := h n G
      have hrun := Stepped.mapOut_runs (f := fun x => post (ofWord x)) hr
      have hle : numColorings G k < 2 ^ (n * k + 1) := by
        rw [← stColor stAdj k n G]
        exact lt_of_le_of_lt (SplitCount.cntN_le _ _) (Nat.pow_lt_pow_right (by norm_num) (by omega))
      simp only [ofWord_binary_lt hle] at hrun
      exact ⟨T, hrun, hT⟩)
  exact ⟨M, C, hfin, fun n G => hM ⟨n, G⟩⟩
end FromPrinted.Consequences
