-- Prove2me | solution 1 for Eight.Fact.sum_words_count
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-05T04:14:44.702343+00:00
-- url     : https://prove2.me/submissions/e89604b8-f73d-42b6-ae52-c01b4a99bdd5

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_29.hex_cb.Def_Eight_SecCrossing_FactDefs
import Definitions.hex_62.hex_e1.Def_Eight_SecCrossing_Blocks
import Definitions.hex_a7.hex_33.Def_Eight_SecCrossing_Chunk
import Definitions.hex_07.hex_d6.Def_Eight_SecCrossing_MulOut
import Mathlib.Tactic
import Definitions.hex_7b.hex_a8.Def_Eight_SecCrossing_Fact
import Theorems.hex_f9.hex_b4.Thm_Eight_Fact_card_filter_range
import Theorems.hex_ec.hex_94.Thm_Eight_Fact_eq_map_getD
import Theorems.hex_54.hex_14.Thm_Eight_Fact_getD_map_range
import Theorems.hex_c4.hex_9f.Thm_Eight_Fact_countP_getD
import Theorems.hex_31.hex_55.Thm_Groundwork_PB_comp
import Theorems.hex_e1.hex_e4.Thm_Groundwork_PolyT_comp
import Theorems.hex_9e.hex_e8.Thm_Groundwork_PolyT_congr
import Theorems.hex_6c.hex_05.Thm_Groundwork_PolyT_count
import Theorems.hex_f6.hex_ab.Thm_Groundwork_PolyT_filter
import Theorems.hex_b7.hex_d3.Thm_Groundwork_PolyT_map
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
import Theorems.hex_62.hex_b5.Thm_Groundwork_Unary_comp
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
attribute [local fun_prop] Groundwork.PolyT.comp
attribute [local fun_prop] Groundwork.PolyT.count
attribute [local fun_prop] Groundwork.PolyT.filter
attribute [local fun_prop] Groundwork.PolyT.map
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
open Eight
open Groundwork Groundwork.Prog PaddedDescent.F Finset
open Eight.Fact
namespace Eight.Fact
theorem _root_.solution (t i : ℕ) (g : ℕ → Bool → ℤ) :
    ∑ Q ∈ words t, (if Q.count true = i then ∏ s ∈ range t, g s (Q.getD s false) else 0) =
      ∑ S ∈ (range t).powersetCard i, ∏ s ∈ range t, g s (decide (s ∈ S)) := by
  rw [← sum_filter]
  refine sum_nbij' (fun Q => (range t).filter fun s => Q.getD s false = true) (fun S => (List.range t).map fun s => decide (s ∈ S)) ?_ ?_ ?_ ?_ ?_
  · intro Q hQ
    rw [mem_filter, mem_words] at hQ
    rw [mem_powersetCard]
    exact ⟨filter_subset _ _, by rw [card_filter_range, countP_getD hQ.1, hQ.2]⟩
  · intro S hS
    rw [mem_powersetCard] at hS
    rw [mem_filter, mem_words]
    refine ⟨by simp, ?_⟩
    rw [List.count, List.countP_map, ← hS.2, ← card_filter_range]
    congr 1
    ext s
    simp only [mem_filter, mem_range, Function.comp, beq_true, decide_eq_true_eq]
    exact ⟨fun h => h.2, fun h => ⟨mem_range.1 (hS.1 h), h⟩⟩
  · intro Q hQ
    rw [mem_filter, mem_words] at hQ
    obtain ⟨rfl, -⟩ := hQ
    conv_rhs => rw [eq_map_getD Q]
    refine List.map_congr_left fun s hs => ?_
    simp [List.mem_range.1 hs]
  · intro S hS
    rw [mem_powersetCard] at hS
    ext s
    simp only [mem_filter, mem_range]
    constructor
    · rintro ⟨h1, h2⟩
      rw [getD_map_range h1] at h2
      simpa using h2
    · intro h
      have h1 := mem_range.1 (hS.1 h)
      exact ⟨h1, by rw [getD_map_range h1]; simpa using h⟩
  · intro Q _
    refine prod_congr rfl fun s hs => ?_
    congr 1
    simp [mem_range.1 hs]
end Eight.Fact
