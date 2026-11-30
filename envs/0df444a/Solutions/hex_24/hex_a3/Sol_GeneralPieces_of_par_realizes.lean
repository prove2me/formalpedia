-- Prove2me | solution 1 for GeneralPieces.of_par_realizes
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-05T05:23:00.820808+00:00
-- url     : https://prove2.me/submissions/50ce2a2f-21f0-479e-9341-8391b2a9b23d

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_43.hex_74.Def_AppRunningTimeStatement
import Definitions.hex_3c.hex_e5.Def_GeneralPieces_Trim_Cert
import Definitions.hex_c5.hex_94.Def_PaddedDescent_F_FuelCert
import Definitions.hex_07.hex_a1.Def_GeneralPieces_DefGenPieces_Conv
import Theorems.hex_ad.hex_7f.Thm_GeneralPieces_DefGenPieces_abs_lt
import Theorems.hex_fc.hex_20.Thm_GeneralPieces_DefGenPieces_logb_nonneg
import Theorems.hex_ce.hex_eb.Thm_GeneralPieces_valF_eq
import Theorems.hex_6a.hex_da.Thm_GeneralPieces_valF_polyT
import Theorems.hex_23.hex_71.Thm_Groundwork_Decode_clauseDec_polyT
import Theorems.hex_47.hex_d6.Thm_Groundwork_Decode_slotDec_polyT
import Theorems.hex_41.hex_05.Thm_Groundwork_Decode_width_polyT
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
import Theorems.hex_b6.hex_87.Thm_Groundwork_Prog_NetE_Pc_polyT
import Theorems.hex_b3.hex_93.Thm_Groundwork_Prog_NetE_betaC_polyT
import Theorems.hex_da.hex_cd.Thm_Groundwork_Prog_NetE_capWord_polyT
import Theorems.hex_8a.hex_9e.Thm_Groundwork_Prog_NetE_cap_le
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
import Theorems.hex_12.hex_0b.Thm_Groundwork_TM_Run_trans
import Theorems.hex_62.hex_b5.Thm_Groundwork_Unary_comp
import Theorems.hex_aa.hex_0a.Thm_Groundwork_block_polyT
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
import Theorems.hex_19.hex_98.Thm_PaddedDescent_F_cap_polyT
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



set_option autoImplicit false
section
section
open GeneralPieces
open Finset Groundwork Groundwork.Prog PaddedDescent.F ClauseBound.Alg ClauseBound.Gen AppRunningTime
open DefGenPieces Trim
namespace GeneralPieces
theorem _root_.solution {P : PiecesF} {ρ : ℝ} {c : ℕ} (hP : Par P ρ c) (hK : P.Keeps) (h1 : 1 / 2 ≤ ρ) (h2 : ρ < 1) {A : (lam : ℕ) → ℕ → Pieces.Four lam}
    (hR : ∀ lam, 1 ≤ lam → Realizes P 0 lam (A lam)) : IsPieces ρ (max (c + 1) (2 * P.m)) P A (valOf P) := by
  have hc : c < max (c + 1) (2 * P.m) := lt_of_lt_of_le (Nat.lt_succ_self c) (le_max_left _ _)
  have hn : ∀ lam, 1 ≤ lam → ∀ pad : U, 2 ^ (max (c + 1) (2 * P.m) * lam) ≤ pad.length → 2 ^ P.need 0 lam ≤ pad.length := fun lam hl pad hp =>
    le_trans (Nat.pow_le_pow_right (by norm_num) ((hP.need 0 lam hl).trans (Nat.mul_le_mul_right _ hc.le))) hp
  have hcap : ∀ lam, 1 ≤ lam → ∀ pad : U, 2 ^ (max (c + 1) (2 * P.m) * lam) ≤ pad.length → ∀ i < P.cnt 0 lam, ∀ tr,
      2 ^ P.cap tr 0 lam i ≤ pad.length := fun lam hl pad hp i hi tr =>
    le_trans (Nat.pow_le_pow_right (by norm_num) (((hP.spec 0 lam hl).cap_le tr i hi).trans (Nat.mul_le_mul_right _ (le_max_right _ _)))) hp
  exact {
    rho_ge := h1
    rho_lt := h2
    c_pos := by omega
    d_pos := fun lam hl => (hP.spec 0 lam hl).d_pos
    sum := fun lam hl => (hR lam hl).1
    row := fun lam hl pad hp i hi => ((hR lam hl).2.2 pad (hn lam hl pad hp) i hi).1
    col := fun lam hl pad hp i hi => ((hR lam hl).2.2 pad (hn lam hl pad hp) i hi).2.1
    caps := fun lam hl i hi => by
      have h3 : P.cap false 0 lam i + P.cap true 0 lam i ≤ capSum P 0 lam :=
        Finset.le_sup (f := fun i => P.cap false 0 lam i + P.cap true 0 lam i) (Finset.mem_range.2 hi)
      have h4 : ((P.cap false 0 lam i + P.cap true 0 lam i : ℕ) : ℝ) ≤ capSum P 0 lam := by exact_mod_cast h3
      have h5 : (c : ℝ) ≤ (max (c + 1) (2 * P.m) : ℕ) := by exact_mod_cast hc.le
      have h6 := mul_le_mul_of_nonneg_right h5 (logb_nonneg hl)
      have h7 := hP.caps 0 lam hl
      linarith
    card := fun lam hl => (hP.cnt 0 lam hl).trans (Nat.pow_le_pow_right (by omega) hc.le)
    size_d := fun lam hl => (hP.d 0 lam hl).trans_le (Nat.pow_le_pow_right (by norm_num) (Nat.pow_le_pow_right (by omega) hc.le))
    size_A := fun lam hl i hi x y u v => abs_lt ((hR lam hl).2.1 i hi x y u v) (hP.bits 0 lam hl) hl hc
    size_f := fun lam hl pad hp i hi tr x y θ =>
      ⟨abs_lt (((hR lam hl).2.2 pad (hn lam hl pad hp) i hi).2.2 tr x y θ).1 (hP.bits 0 lam hl) hl hc,
        abs_lt (((hR lam hl).2.2 pad (hn lam hl pad hp) i hi).2.2 tr x y θ).2 (hP.bits 0 lam hl) hl hc⟩
    time_cnt := hK.cnt.comp (h := fun lam : U => (([] : U), lam)) (by fun_prop)
    time_d := hK.d.comp (g := fun lam : U => (([] : U), lam)) (by fun_prop)
    time_cap := hK.cap.comp (h := fun p : Bool × U × ℕ => (p.1, ([] : U), p.2.1, p.2.2)) (by fun_prop)
    time_top := hK.top
    time_bot := hK.bot
    time_val := (valF_polyT hK).comp (g := fun q : ValQ => ((q.1, false), (([] : U), q.2.1.2), q.2.2)) (by fun_prop)
    val_eq := fun lam hl pad hp i hi x y u v => (valF_eq (hR lam hl) (hn lam hl pad hp) hi (hcap lam hl pad hp i hi) x y u v).1 }
end GeneralPieces
