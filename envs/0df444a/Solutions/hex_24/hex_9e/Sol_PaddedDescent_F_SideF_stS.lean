-- Prove2me | solution 1 for PaddedDescent.F.SideF.stS
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-05T04:39:47.698634+00:00
-- url     : https://prove2.me/submissions/8bae7f08-4a8b-46bb-8a4d-f37fbae70aac

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_60.hex_bf.Def_PaddedDescent_F_RebalG
import Definitions.hex_1e.hex_e9.Def_PaddedDescent_F_Price
import Definitions.hex_86.hex_dc.Def_StepMachines_Prog_SidePresents
import Definitions.hex_c1.hex_21.Def_NetworkStatements
import Mathlib.Algebra.Polynomial.Coeff
import Definitions.hex_da.hex_75.Def_PaddedDescent_F_SideF
import Theorems.hex_95.hex_a1.Thm_PaddedDescent_F_SideF_itemF_eq
import Theorems.hex_61.hex_1f.Thm_Groundwork_Grid_node_lt
import Theorems.hex_91.hex_e4.Thm_Groundwork_Grid_sideN_c
import Theorems.hex_4c.hex_80.Thm_Groundwork_Grid_sideN_lab
import Theorems.hex_77.hex_da.Thm_Groundwork_PolyT_length
import Theorems.hex_3b.hex_4d.Thm_Groundwork_Prog_map_range_eq_ofFn
import Theorems.hex_5e.hex_ab.Thm_Groundwork_Prog_presents
import Theorems.hex_01.hex_6f.Thm_Groundwork_Prog_sideN_W_eq
import Theorems.hex_67.hex_53.Thm_Groundwork_Prog_sideN_f_eq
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
import Theorems.hex_92.hex_a3.Thm_PaddedDescent_F_RebalF_presents
import Theorems.hex_2e.hex_da.Thm_PaddedDescent_F_prodL_eq
attribute [local fun_prop] Groundwork.PolyT.length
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
open PaddedDescent PaddedDescent.F PaddedDescent.F.SideF
open Groundwork Groundwork.Prog Groundwork.Grid Finset
namespace PaddedDescent.F.SideF
theorem _root_.solution : StS := by
  intro pad gU tr ℓU y T h
  refine RebalF.presents sideF _ _ (fun a => rfl) (fun a b hab => sideN_c _ _ _ _ _ hab)
    (fun a b hab => sideN_lab _ _ _ _ _ hab) (fun a z hz => ?_) (fun a b z θ hab hz hθ => ?_)
  · change sideWF gU.length tr ℓU.length y T (a.val, z) = _
    rw [sideN_W_eq (lam := fun n : ℕ => n) (instOf (K := gU.length * gU.length) T) ℓU.length y a hz]
    unfold sideWF sideWv
    cases sideChk gU.length tr (fun n : ℕ => n) ((ℓU.length, y), (a.val, z)) with
    | false => simp
    | true =>
      simp only [cond_true, if_true, prodL_eq]
      refine Finset.prod_congr rfl fun i hi => ?_
      rw [dif_pos (node_lt tr a.2 (Finset.mem_range.1 hi)), instOf, map_range_eq_ofFn]
  · change sideFF pad gU.length tr ℓU.length y ((a.val, b.val), (z, θ)) = _
    rw [sideN_f_eq (lam := fun n : ℕ => n) (instOf (K := gU.length * gU.length) T) ℓU.length y hab hz hθ]
    unfold sideFF sideFv
    cases sideEdges gU.length tr (fun n : ℕ => n) ((ℓU.length, y), ((a.val, b.val), (z, θ))) with
    | false => simp
    | true =>
      simp only [cond_true, if_true, prodL_eq, itemF_eq _ _ _ _ _ _ _ _ _ h]
end PaddedDescent.F.SideF
