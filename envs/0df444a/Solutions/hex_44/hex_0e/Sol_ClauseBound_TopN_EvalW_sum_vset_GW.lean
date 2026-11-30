-- Prove2me | solution 1 for ClauseBound.TopN.EvalW.sum_vset_GW
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-05T04:17:58.351204+00:00
-- url     : https://prove2.me/submissions/cbda19be-87a8-4acb-a999-3ff96c1fc0f0

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_70.hex_6d.Def_ClauseBound_TopN_Defs
import Definitions.hex_50.hex_61.Def_PaddedDescent_F_MarkProf
import Definitions.hex_87.hex_e3.Def_PaddedDescent_F_MarkPi
import Definitions.hex_87.hex_e3.Def_PaddedDescent_F_MarkPi
import Definitions.hex_29.hex_8a.Def_ClauseBound_TopN_EvalW
import Theorems.hex_1e.hex_91.Thm_ClauseBound_TopN_EvalW_prod_map_range
import Theorems.hex_9e.hex_e4.Thm_ClauseBound_TopN_EvalW_sum_powerset_Icc
import Theorems.hex_09.hex_a0.Thm_ClauseBound_TopN_EvalW_GW_mul_sgnP
import Theorems.hex_5b.hex_3c.Thm_Groundwork_Host_upd_none
import Theorems.hex_c2.hex_4d.Thm_Groundwork_Host_withIO_none
import Theorems.hex_69.hex_76.Thm_Groundwork_Host_withIO_some
import Theorems.hex_cc.hex_2e.Thm_Groundwork_PolyT_all
import Theorems.hex_f6.hex_ab.Thm_Groundwork_PolyT_filter
import Theorems.hex_77.hex_da.Thm_Groundwork_PolyT_length
import Theorems.hex_b7.hex_d3.Thm_Groundwork_PolyT_map
import Theorems.hex_12.hex_0b.Thm_Groundwork_TM_Run_trans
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
import Theorems.hex_82.hex_58.Thm_PaddedDescent_F_Mark_Pi_card_layP_vset
import Theorems.hex_5d.hex_e8.Thm_PaddedDescent_F_Mark_Pi_layer_lt
import Theorems.hex_ba.hex_d0.Thm_PaddedDescent_F_Mark_Pi_sum_powerset_layers
attribute [local fun_prop] Groundwork.PolyT.all
attribute [local fun_prop] Groundwork.PolyT.filter
attribute [local fun_prop] Groundwork.PolyT.length
attribute [local fun_prop] Groundwork.PolyT.map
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



set_option autoImplicit false
section
section
open ClauseBound ClauseBound.TopN ClauseBound.TopN.EvalW
open Groundwork Groundwork.Prog Finset PaddedDescent.F PaddedDescent.F.Mark
namespace ClauseBound.TopN.EvalW
theorem _root_.solution (σ : ℕ → Bool) (w : ℕ) (ws : List ℤ) (lo hi : List ℕ) (Ls : List Fml) (hw : ∀ i < Ls.length, hi.getD i 0 ≤ w) :
    (∑ P ∈ (vset σ Ls).powerset,
      if ∀ i < Ls.length, (layP Ls P i).card ≤ w then GW Ls.length ws lo hi (fun i => (layP Ls P i).card) * sgnP Ls P else 0) =
      ((List.range Ls.length).map fun i =>
        ∑ j ∈ Finset.Icc (lo.getD i 0) (hi.getD i 0), ws.getD i 0 ^ j * ((nvio σ (Ls.getD i [])).choose j : ℤ)).prod := by
  rw [prod_map_range]
  have h1 := Pi.sum_powerset_layers (fun e => (clAt Ls e).1)
    (fun i P => if lo.getD i 0 ≤ P.card ∧ P.card ≤ hi.getD i 0 then ws.getD i 0 ^ P.card else 0) Ls.length (vset σ Ls)
    fun e he => Pi.layer_lt Ls (mem_range.1 (mem_filter.1 he).1)
  have h2 : ∀ i ∈ range Ls.length, (∑ P ∈ ((vset σ Ls).filter fun e => (clAt Ls e).1 = i).powerset,
      if lo.getD i 0 ≤ P.card ∧ P.card ≤ hi.getD i 0 then ws.getD i 0 ^ P.card else 0) =
      ∑ j ∈ Finset.Icc (lo.getD i 0) (hi.getD i 0), ws.getD i 0 ^ j * ((nvio σ (Ls.getD i [])).choose j : ℤ) := by
    intro i _
    rw [sum_powerset_Icc, ← Pi.card_layP_vset σ Ls i]
    rfl
  rw [← prod_congr rfl h2, ← h1]
  refine sum_congr rfl fun P hPm => ?_
  have hsub : P ⊆ Finset.range (cls Ls).length := (Finset.mem_powerset.1 hPm).trans (Finset.filter_subset _ _)
  have h3 := GW_mul_sgnP ws lo hi Ls hsub
  by_cases hc : ∀ i < Ls.length, (layP Ls P i).card ≤ w
  · rw [if_pos hc, h3]
    rfl
  · rw [if_neg hc]
    simp only [not_forall] at hc
    obtain ⟨i, hi', hlt⟩ := hc
    refine (prod_eq_zero (mem_range.2 hi') (if_neg fun h => hlt (h.2.trans (hw i hi')))).symm
end ClauseBound.TopN.EvalW
