-- Prove2me | solution 1 for ClauseBound.Alg.CertTop.needTopC_polyT
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-05T04:23:51.762474+00:00
-- url     : https://prove2.me/submissions/b7b16045-cdf3-4d40-9c07-c397ad7d89f7

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_3a.hex_bc.Def_ClauseBound_Alg_Top
import Definitions.hex_36.hex_cf.Def_ClauseBound_Alg_CertCount
import Definitions.hex_b8.hex_d4.Def_PaddedDescent_BrutePad
import Definitions.hex_54.hex_c1.Def_CountKSat_Poly
import Definitions.hex_b5.hex_df.Def_ToTuring_Poly_Sat
import Definitions.hex_17.hex_83.Def_ClauseBound_Alg_CertTop
import Theorems.hex_c7.hex_e0.Thm_ClauseBound_Alg_CertTop_litAt_polyT3
import Theorems.hex_cd.hex_99.Thm_ClauseBound_Alg_CertTop_varAt_polyT3
import Theorems.hex_d3.hex_fe.Thm_ClauseBound_Alg_CertTop_slotsOf_polyT3
import Theorems.hex_c2.hex_d8.Thm_ClauseBound_Alg_CertTop_linkB_polyT3
import Theorems.hex_00.hex_f6.Thm_ClauseBound_Alg_CertTop_locals_polyT3
import Theorems.hex_a0.hex_3b.Thm_ClauseBound_Alg_CertTop_links_polyT3
import Theorems.hex_93.hex_f8.Thm_ClauseBound_Alg_CertTop_wF_polyT3
import Theorems.hex_fd.hex_f9.Thm_ClauseBound_Alg_CertTop_fF_polyT3
import Theorems.hex_52.hex_14.Thm_ClauseBound_Alg_CertTop_capF_unary3
import Theorems.hex_69.hex_e9.Thm_ClauseBound_Alg_CertTop_unary_max
import Theorems.hex_c1.hex_ed.Thm_ClauseBound_Alg_CertTop_unary_size
import Theorems.hex_3d.hex_5b.Thm_ClauseBound_Alg_CertTop_root9_polyT
import Theorems.hex_3c.hex_ae.Thm_ClauseBound_Alg_CertTop_PtopK_unary
import Theorems.hex_af.hex_f3.Thm_ClauseBound_Alg_CertTop_lamTopK_unary
import Theorems.hex_67.hex_f2.Thm_ClauseBound_Alg_CertTop_entry_unary
import Theorems.hex_22.hex_5c.Thm_ClauseBound_Alg_CertTop_maxFour_polyT
import Theorems.hex_7b.hex_53.Thm_ClauseBound_Alg_CertCount_mu_polyT2
import Theorems.hex_34.hex_3c.Thm_ClauseBound_Alg_CertCount_mu_unary2
import Theorems.hex_5a.hex_4c.Thm_ClauseBound_Alg_CertCount_rows_polyT2
import Theorems.hex_23.hex_71.Thm_Groundwork_Decode_clauseDec_polyT
import Theorems.hex_47.hex_d6.Thm_Groundwork_Decode_slotDec_polyT
import Theorems.hex_41.hex_05.Thm_Groundwork_Decode_width_polyT
import Theorems.hex_31.hex_55.Thm_Groundwork_PB_comp
import Theorems.hex_ad.hex_bc.Thm_Groundwork_PB_const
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
import Theorems.hex_62.hex_b5.Thm_Groundwork_Unary_comp
import Theorems.hex_76.hex_03.Thm_Groundwork_Unary_const
import Theorems.hex_60.hex_ff.Thm_Groundwork_Unary_poly
import Theorems.hex_aa.hex_0a.Thm_Groundwork_block_polyT
import Theorems.hex_6d.hex_3a.Thm_Groundwork_query0_polyT
import Theorems.hex_c7.hex_60.Thm_Groundwork_tri_polyT
import Theorems.hex_56.hex_9f.Thm_P2M_Groundwork_PB_id__8af0b594aff4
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
import Theorems.hex_19.hex_98.Thm_PaddedDescent_F_cap_polyT
import Theorems.hex_7c.hex_f9.Thm_WidthK_Prog_polyT_heartsP
import Theorems.hex_bc.hex_a4.Thm_WidthK_Prog_polyT_maskP
import Theorems.hex_90.hex_57.Thm_WidthK_Prog_polyT_pickK
import Theorems.hex_00.hex_1a.Thm_WidthK_Prog_polyT_stepK
import Theorems.hex_51.hex_6a.Thm_WidthK_Prog_polyT_tryT
attribute [local fun_prop] ClauseBound.Alg.CertCount.mu_polyT2
attribute [local fun_prop] ClauseBound.Alg.CertCount.mu_unary2
attribute [local fun_prop] ClauseBound.Alg.CertCount.rows_polyT2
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
attribute [local fun_prop] PaddedDescent.F.cap_polyT
attribute [local fun_prop] WidthK.Prog.polyT_heartsP
attribute [local fun_prop] WidthK.Prog.polyT_maskP
attribute [local fun_prop] WidthK.Prog.polyT_pickK
attribute [local fun_prop] WidthK.Prog.polyT_stepK
attribute [local fun_prop] WidthK.Prog.polyT_tryT


attribute [local fun_prop] ClauseBound.Alg.CertTop.litAt_polyT3
attribute [local fun_prop] ClauseBound.Alg.CertTop.varAt_polyT3
attribute [local fun_prop] ClauseBound.Alg.CertTop.slotsOf_polyT3
attribute [local fun_prop] ClauseBound.Alg.CertTop.linkB_polyT3
attribute [local fun_prop] ClauseBound.Alg.CertTop.locals_polyT3
attribute [local fun_prop] ClauseBound.Alg.CertTop.links_polyT3
attribute [local fun_prop] ClauseBound.Alg.CertTop.wF_polyT3
attribute [local fun_prop] ClauseBound.Alg.CertTop.fF_polyT3
attribute [local fun_prop] ClauseBound.Alg.CertTop.capF_unary3
attribute [local fun_prop] ClauseBound.Alg.CertTop.unary_max
attribute [local fun_prop] ClauseBound.Alg.CertTop.unary_size
attribute [local fun_prop] ClauseBound.Alg.CertTop.root9_polyT
attribute [local fun_prop] ClauseBound.Alg.CertTop.PtopK_unary
attribute [local fun_prop] ClauseBound.Alg.CertTop.lamTopK_unary

set_option autoImplicit false
section
section
open ClauseBound ClauseBound.Alg ClauseBound.Alg.CertTop
open Groundwork Groundwork.Prog Groundwork.Prog.Count PaddedDescent PaddedDescent.F ClauseBound.Alg.CertCount CountKSat CountKSat.Poly
variable {α : Type} [Enc α]
variable {Idx : Type} [Enc Idx] (S : Solver Idx)
namespace ClauseBound.Alg.CertTop
theorem _root_.solution (hP : S.Poly) {b : α → U} {i : α → Idx} {k m : α → ℕ} (hb : PolyT b) (hi : PolyT i) (hk : Unary k) (hm : Unary m) :
    PolyT fun x => needTopC S (b x) (i x) (k x) (m x) := by
  have hK : Unary fun x => S.K (i x) := hP.K.comp hi
  have hK' : PolyT fun x => S.K (i x) := hK.poly
  have hg : Unary fun x => 3 * S.K (i x) ^ 8 := by fun_prop
  have hl : Unary fun x => lamTopK (S.K (i x)) (3 * S.K (i x) ^ 8) (k x) (m x) := lamTopK_unary hK hg hk hm
  have hl' := hl.poly
  have hq : Unary fun x => PtopK (3 * S.K (i x) ^ 8) (k x) (m x) := PtopK_unary hg hk hm
  have hq' := hq.poly
  have hn : PolyT fun x => S.needC (b x, i x, List.replicate (lamTopK (S.K (i x)) (3 * S.K (i x) ^ 8) (k x) (m x)) (),
      List.replicate (PtopK (3 * S.K (i x) ^ 8) (k x) (m x) * (2 * (3 * S.K (i x) ^ 8) / S.K (i x))) ()) :=
    PolyT.comp hP.needC (PolyT.prodMk hb (PolyT.prodMk hi (PolyT.prodMk hl (entry_unary hK hq))))
  have hv : PolyT fun q : α × ℕ =>
      max (max (3 * S.K (i q.1) ^ 8 * Nat.size (S.K (i q.1)))
          (PtopK (3 * S.K (i q.1) ^ 8) (k q.1) (m q.1) * (2 * (3 * S.K (i q.1) ^ 8) / S.K (i q.1) + 1)))
        (max ((S.K (i q.1) - 1) * lamTopK (S.K (i q.1)) (3 * S.K (i q.1) ^ 8) (k q.1) (m q.1)) q.2) := by
    have h1 : PolyT fun q : α × ℕ => S.K (i q.1) := PolyT.comp (f := fun x => S.K (i x)) hK' PolyT.id'.fst
    have h2 : PolyT fun q : α × ℕ => lamTopK (S.K (i q.1)) (3 * S.K (i q.1) ^ 8) (k q.1) (m q.1) := PolyT.comp (f := fun x => lamTopK (S.K (i x)) (3 * S.K (i x) ^ 8) (k x) (m x)) hl' PolyT.id'.fst
    have h3 : PolyT fun q : α × ℕ => PtopK (3 * S.K (i q.1) ^ 8) (k q.1) (m q.1) := PolyT.comp (f := fun x => PtopK (3 * S.K (i x) ^ 8) (k x) (m x)) hq' PolyT.id'.fst
    exact maxFour_polyT h1 h3 h2 PolyT.id'.snd
  have hb' : PolyT fun q : α × ℕ => (b q.1).length := by fun_prop
  unfold needTopC
  exact PolyT.optionBind (PolyT.ite' (PolyT.decide_le hv hb') (PolyT.some' hv) (PolyT.const none)) hn
end ClauseBound.Alg.CertTop
