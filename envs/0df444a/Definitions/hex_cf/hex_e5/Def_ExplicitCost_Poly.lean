-- Prove2me | Definitions.hex_cf.hex_e5.Def_ExplicitCost_Poly
-- name    : ExplicitCost_Poly
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-05T08:24:26.226972+00:00
-- url     : https://prove2.me/theorems/cfe5de52-6216-42a5-a056-9c9954447ef8
-- title:
--   Poly
-- statement:
--   Definitions and structural lemmas for Poly, from Anthropic’s pinned ETH development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/rates/ExplicitCost/Poly.lean

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_ab.hex_af.Def_ExplicitCost_EntryDefs
import Definitions.hex_1a.hex_bb.Def_QueryMachines_Poly
import Definitions.hex_0c.hex_7b.Def_PaddedDescent_F_CertNet
import Mathlib.Tactic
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
import Theorems.hex_23.hex_71.Thm_Groundwork_Decode_clauseDec_polyT
import Theorems.hex_47.hex_d6.Thm_Groundwork_Decode_slotDec_polyT
import Theorems.hex_41.hex_05.Thm_Groundwork_Decode_width_polyT
import Theorems.hex_ad.hex_bc.Thm_Groundwork_PB_const
import Theorems.hex_cc.hex_2e.Thm_Groundwork_PolyT_all
import Theorems.hex_59.hex_74.Thm_Groundwork_PolyT_any
import Theorems.hex_e1.hex_e4.Thm_Groundwork_PolyT_comp
import Theorems.hex_9e.hex_e8.Thm_Groundwork_PolyT_congr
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
import Theorems.hex_00.hex_11.Thm_Groundwork_Sparsify_StackOK_mem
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
import Theorems.hex_76.hex_03.Thm_Groundwork_Unary_const
import Theorems.hex_dc.hex_f5.Thm_Groundwork_Unary_of_length
import Theorems.hex_60.hex_ff.Thm_Groundwork_Unary_poly
import Theorems.hex_aa.hex_0a.Thm_Groundwork_block_polyT
import Theorems.hex_33.hex_d3.Thm_Groundwork_digit_polyT
import Theorems.hex_6d.hex_3a.Thm_Groundwork_query0_polyT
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
import Theorems.hex_19.hex_98.Thm_PaddedDescent_F_cap_polyT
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
attribute [local fun_prop] Groundwork.Decode.clauseDec_polyT
attribute [local fun_prop] Groundwork.Decode.slotDec_polyT
attribute [local fun_prop] Groundwork.Decode.width_polyT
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
attribute [local fun_prop] PaddedDescent.F.cap_polyT


set_option autoImplicit false
section
section
namespace ExplicitCost
open Finset Groundwork Groundwork.Prog Groundwork.Prog.NetE Eight Eight.SecNetworks Eight.ViaGrouping Paper QueryMachines Printed PaddedDescent.F.CertNet
variable {α : Type} [Enc α]
theorem keepsU_askedData : KeepsU askedData.under.toPaperNetwork where
  n := Unary.of_length (w := fun p : DataInput × ℕ => p.1.2.2.1.getD p.2 []) (by fun_prop)
  cap := Unary.of_length (w := fun p : DataInput × ℕ × ℕ => (p.1.2.2.2.getD p.2.1 []).getD p.2.2 []) (by fun_prop)
theorem kOf_unary {u : α → X0 DataInput} (hu : PolyT u) : Unary fun t => kOf (u t) :=
  Unary.of_length (w := fun t => (u t).1.1.1.1) (by fun_prop)
theorem gOf_unary {u : α → X0 DataInput} (hu : PolyT u) : Unary fun t => gOf (u t) :=
  Unary.of_length (w := fun t => (u t).1.1.1.2) (by fun_prop)
theorem qMb_joint {C : Type} [HasSize C] [Enc C] {Np : Procs C} (h : KeepsU Np.toPaperNetwork) {K g : α → ℕ} {u : α → (X0 C × ℕ) × ℕ} (hK : PolyT K) (hg : Unary g) (hu : PolyT u) :
    PolyT fun t => qMb (K t) (g t) Np (u t) := by
  have := hg.poly
  unfold qMb; fun_prop (disch := assumption)
theorem qPsi_joint {C : Type} [HasSize C] [Enc C] {Np : Procs C} (h : KeepsU Np.toPaperNetwork) {K g : α → ℕ} {u : α → (X0 C × ℕ) × ℕ} (hK : PolyT K) (hg : Unary g) (hu : PolyT u) :
    PolyT fun t => qPsi (K t) (g t) Np (u t) := by
  have := hg.poly
  unfold qPsi; fun_prop (disch := assumption)
theorem isYes_polyT : PolyT fun v : ℤ => decide (v ≠ 0) :=
  (by fun_prop : PolyT fun v : ℤ => decide (0 < v.natAbs)).congr fun _ => decide_eq_decide.2 Int.natAbs_pos
theorem qW_data : PolyT fun u : (X0 DataInput × ℕ) × ℕ => qW (kOf u.1.1) (gOf u.1.1) askedData.under.toPaperNetwork u :=
  qW2 keepsU_askedData (kOf_unary (by fun_prop)).poly (gOf_unary (by fun_prop)) (by fun_prop)
theorem qF_data : PolyT fun u : (X0 DataInput × ℕ) × ℕ => qF (kOf u.1.1) (gOf u.1.1) askedData.under.toPaperNetwork u :=
  qF2 keepsU_askedData (kOf_unary (by fun_prop)).poly (gOf_unary (by fun_prop)) (by fun_prop)
theorem qMb_data : PolyT fun u : (X0 DataInput × ℕ) × ℕ => qMb (kOf u.1.1) (gOf u.1.1) askedData.under u :=
  qMb_joint keepsU_askedData (kOf_unary (by fun_prop)).poly (gOf_unary (by fun_prop)) (by fun_prop)
theorem qPsi_data : PolyT fun u : (X0 DataInput × ℕ) × ℕ => qPsi (kOf u.1.1) (gOf u.1.1) askedData.under u :=
  qPsi_joint keepsU_askedData (kOf_unary (by fun_prop)).poly (gOf_unary (by fun_prop)) (by fun_prop)
@[instance_reducible] def memCert : QueryMachine.IsPolyQ askedData.mem :=
  haveI := QueryMachine.IsPolyQ.query (A := ℤ) (h := fun x : DataInput × WQ => (Sum.inl x.2 : NetQuery)) (by fun_prop)
  QueryMachine.IsPolyQ.mapOut (QueryMachine.query fun x : DataInput × WQ => (Sum.inl x.2 : NetQuery)) isYes_polyT
@[instance_reducible] def wCert : QueryMachine.IsPolyQ askedData.W :=
  QueryMachine.IsPolyQ.query (A := ℤ) (h := fun x : DataInput × WQ => (Sum.inr (Sum.inl x.2) : NetQuery)) (by fun_prop)
@[instance_reducible] def psiCert : QueryMachine.IsPolyQ askedData.Ψ :=
  QueryMachine.IsPolyQ.query (A := ℤ) (h := fun x : DataInput × PsiQ => (Sum.inr (Sum.inr (Sum.inl x.2)) : NetQuery)) (by fun_prop)
@[instance_reducible] def fCert : QueryMachine.IsPolyQ askedData.f :=
  QueryMachine.IsPolyQ.query (A := ℤ) (h := fun x : DataInput × FQ => (Sum.inr (Sum.inr (Sum.inr x.2)) : NetQuery)) (by fun_prop)
@[instance_reducible] def wDataCert : QueryMachine.IsPolyQ wData :=
  haveI := memCert
  haveI := wCert
  haveI := QueryMachine.IsPolyQ.mapIn qW_data askedData.mem
  haveI := QueryMachine.IsPolyQ.mapIn qW_data askedData.W
  QueryMachine.IsPolyQ.gated _ _
@[instance_reducible] def psiDataCert : QueryMachine.IsPolyQ psiData :=
  haveI := memCert
  haveI := psiCert
  haveI := QueryMachine.IsPolyQ.mapIn qW_data askedData.mem
  haveI := QueryMachine.IsPolyQ.mapIn qMb_data askedData.mem
  haveI := QueryMachine.IsPolyQ.mapIn qPsi_data askedData.Ψ
  haveI := QueryMachine.IsPolyQ.gated (QueryMachine.mapIn (fun u : (X0 DataInput × ℕ) × ℕ => qMb (kOf u.1.1) (gOf u.1.1) askedData.under u) askedData.mem)
    (QueryMachine.mapIn (fun u : (X0 DataInput × ℕ) × ℕ => qPsi (kOf u.1.1) (gOf u.1.1) askedData.under u) askedData.Ψ)
  QueryMachine.IsPolyQ.gated _ _
@[instance_reducible] def fDataCert : QueryMachine.IsPolyQ fData :=
  haveI := memCert
  haveI := fCert
  haveI := QueryMachine.IsPolyQ.mapIn qW_data askedData.mem
  haveI := QueryMachine.IsPolyQ.mapIn qF_data askedData.f
  QueryMachine.IsPolyQ.gated _ _
@[instance_reducible] def termDataCert : QueryMachine.IsPolyQ termData :=
  haveI := wDataCert
  haveI := psiDataCert
  haveI := fDataCert
  haveI := QueryMachine.IsPolyQ.ite (p := fun u : (X0 DataInput × ℕ) × ℕ => isPsi (kOf u.1.1) (gOf u.1.1) u)
    (isPsi2 (kOf_unary (by fun_prop)).poly (gOf_unary (by fun_prop)).poly (by fun_prop)) psiData fData
  haveI := QueryMachine.IsPolyQ.ite (p := fun u : (X0 DataInput × ℕ) × ℕ => isW (gOf u.1.1) u) (isW2 (gOf_unary (by fun_prop)).poly (by fun_prop)) wData
    (QueryMachine.ite (fun u : (X0 DataInput × ℕ) × ℕ => isPsi (kOf u.1.1) (gOf u.1.1) u) psiData fData)
  haveI : QueryMachine.IsPolyQ (QueryMachine.const 1 : QueryMachine NetQuery ℤ ((X0 DataInput × ℕ) × ℕ) ℤ) := QueryMachine.IsPolyQ.const 1
  QueryMachine.IsPolyQ.ite (isOne2 (kOf_unary (by fun_prop)).poly (gOf_unary (by fun_prop)).poly (by fun_prop)) _ _
@[instance_reducible] def entryDataCert : QueryMachine.IsPolyQ entryData :=
  haveI := termDataCert
  haveI := QueryMachine.IsPolyQ.prodRange (N := fun v : X0 DataInput × ℕ => nPairs (gOf v.1) v) termData
    (by have := (gOf_unary (u := fun v : X0 DataInput × ℕ => v.1) (by fun_prop)).poly; unfold nPairs; fun_prop)
  haveI := QueryMachine.IsPolyQ.sumRange (N := fun u : X0 DataInput => nStates (kOf u) (gOf u) askedData.under.toPaperNetwork u)
    (QueryMachine.prodRange (fun v : X0 DataInput × ℕ => nPairs (gOf v.1) v) termData)
    (nStates2 keepsU_askedData (kOf_unary (by fun_prop)).poly (gOf_unary (by fun_prop)) (by fun_prop))
  haveI : QueryMachine.IsPolyQ (QueryMachine.const 0 : QueryMachine NetQuery ℤ (X0 DataInput) ℤ) := QueryMachine.IsPolyQ.const 0
  QueryMachine.IsPolyQ.ite (validB2 keepsU_askedData (kOf_unary (by fun_prop)) (gOf_unary (by fun_prop)) (by fun_prop)) _ _
end ExplicitCost


