-- Prove2me | solution 1 for FromPrinted.FreeCode.allZeroFrom
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-05T12:17:23.414246+00:00
-- url     : https://prove2.me/submissions/13af4bd2-4c21-498c-b6b9-4a47420a7446

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_2c.hex_67.Def_FromPrinted_SatDefs
import Definitions.hex_8e.hex_7e.Def_FromPrinted_Core
import Definitions.hex_26.hex_0e.Def_FreeCode_Reader
import Definitions.hex_74.hex_a1.Def_FreeCode_ReaderCert
import Definitions.hex_e0.hex_59.Def_FreeCode_Random
import Definitions.hex_e2.hex_30.Def_FreeCode_Tied
import Definitions.hex_91.hex_3d.Def_FreeCode_Main
import Definitions.hex_8c.hex_0c.Def_SplitSat_Walk
import Definitions.hex_ac.hex_83.Def_SplitSat_Cert
import Definitions.hex_ab.hex_97.Def_SplitSat_Main
import Definitions.hex_a7.hex_41.Def_SparsifyWidthK_Poly_Sparsify
import Mathlib.Tactic
import Definitions.hex_82.hex_3b.Def_FromPrinted_FreeCode
import Theorems.hex_5b.hex_3c.Thm_Groundwork_Host_upd_none
import Theorems.hex_c2.hex_4d.Thm_Groundwork_Host_withIO_none
import Theorems.hex_69.hex_76.Thm_Groundwork_Host_withIO_some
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
import Theorems.hex_cf.hex_4e.Thm_Groundwork_length_toWord
import Theorems.hex_37.hex_fd.Thm_Groundwork_mem_words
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
import Theorems.hex_c5.hex_db.Thm_SatFree_s_eq_zero_of
import Theorems.hex_cb.hex_04.Thm_SplitSat_endFrom
import Theorems.hex_fd.hex_0c.Thm_SplitSat_eth_and_seth_false
import Theorems.hex_be.hex_28.Thm_SplitSat_stSATsplit
import Theorems.hex_b3.hex_8a.Thm_SplitSat_stTiedTM
import Theorems.hex_10.hex_ef.Thm_SplitSat_stTiedThreeTM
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
open Groundwork Groundwork.Prog WidthK.Prog UniformInK Paper FreeCode SatFree
open SplitSat hiding core3 StCore3Eq StCore3 SATsplit StSATsplit StTiedTM StTiedThreeTM ThreeSatStatement stSATsplit stTiedTM stTiedThreeTM endFrom eth_and_seth_false
open FromPrinted.SplitSat
open scoped NNReal ENNReal
open FromPrinted FromPrinted.FreeCode
namespace FromPrinted.FreeCode
theorem _root_.solution : StTiedThree → StTied → SatFree.AllZero := fun hT3 hT => by
  -- «s_k = 0 for every k ≥ 3»
  have hs : ∀ k : ℕ, 3 ≤ k → s k = 0 := fun k hk => s_eq_zero_of fun δ hδ => by
    rcases Nat.eq_or_lt_of_le hk with rfl | -
    · obtain ⟨_, _, _, M, c, _, -, -, hfin, -, -, -, h⟩ := hT3 (δ : ℝ) hδ
      exact ⟨M, c, hfin, h⟩
    · obtain ⟨_, _, _, _, M, c, _, -, -, hfin, -, -, -, h⟩ := hT k hk (δ : ℝ) hδ
      exact ⟨M, c, hfin, h⟩
  -- «Hence s_∞ = 0»: s_∞ is the supremum of the s_k, k ≥ 3.
  have hInf : sInfty = 0 := by
    unfold sInfty
    simp only [ENNReal.iSup_eq_zero]
    exact hs
  refine ⟨hs, hInf, fun h => ?_, fun h => ?_⟩
  · -- «Theorem 2 gives s_3 = 0, which is the negation of ETH»
    have := h 3 le_rfl
    rw [hs 3 le_rfl] at this
    exact lt_irrefl _ this
  · -- SETH is the statement s_∞ = 1, and 0 ≠ 1.
    have h' : sInfty = 1 := h
    rw [hInf] at h'
    exact zero_ne_one h'
end FromPrinted.FreeCode
