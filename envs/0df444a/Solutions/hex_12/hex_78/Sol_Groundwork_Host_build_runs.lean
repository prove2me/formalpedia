-- Prove2me | solution 1 for Groundwork.Host.build_runs
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-04T17:01:19.794205+00:00
-- url     : https://prove2.me/submissions/0b9f6870-a7f1-43ac-9063-9a9de0d63ad3

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_5d.hex_7a.Def_ToTuring_Machine_Lift
import Definitions.hex_bc.hex_a8.Def_ToTuring_PolyT
import Definitions.hex_78.hex_27.Def_ToTuring_EncLemmas
import Definitions.hex_3b.hex_62.Def_ToTuring_Machine_Host
import Theorems.hex_c2.hex_4d.Thm_Groundwork_Host_withIO_none
import Theorems.hex_69.hex_76.Thm_Groundwork_Host_withIO_some
import Theorems.hex_5b.hex_3c.Thm_Groundwork_Host_upd_none
import Theorems.hex_31.hex_f8.Thm_Groundwork_Host_skip_runs
import Theorems.hex_d9.hex_0e.Thm_Groundwork_Host_buildQ_nil
import Theorems.hex_5c.hex_0c.Thm_Groundwork_Host_buildQ_cons
import Theorems.hex_ae.hex_b0.Thm_Groundwork_TM_Frag_loop_runs_exit
import Theorems.hex_b0.hex_a8.Thm_Groundwork_TM_Frag_loop_runs_iter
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
import Theorems.hex_2f.hex_dd.Thm_Groundwork_wd_bool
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


attribute [local simp] Groundwork.Host.withIO_none
attribute [local simp] Groundwork.Host.withIO_some
attribute [local simp] Groundwork.Host.upd_none

set_option autoImplicit false
section
section
open Groundwork
open TM Turing
open Groundwork.Host
namespace Groundwork.Host
theorem _root_.solution (W : List Bool) (B N : List Sym) : ∀ (l suf : List Bool),
    build.Runs none (withIO W (st (wd suf ++ List.replicate l.length .R) (l.map Sym.bit) B N)) (2 * l.length + 1)
      (withIO W (st (wd (l.reverse ++ suf)) [] B N))
  | [], suf => by
    have h : build.Runs none _ 1 _ := Frag.loop_runs_exit (buildQ_nil W (wd suf) B N)
    simpa using h
  | b :: l, suf => by
    have h := Frag.loop_runs_iter (buildQ_cons W (wd suf ++ List.replicate (b :: l).length .R) (l.map Sym.bit) B N (.bit b))
      (skip_runs _)
      (by
        have := solution W B N l (b :: suf)
        have e : wd (b :: suf) ++ List.replicate l.length Sym.R =
            Sym.L :: Sym.bit b :: (wd suf ++ List.replicate (b :: l).length Sym.R) := by
          simp [wd_cons, wd_bool, List.replicate_succ]
        rw [e] at this
        exact this)
    have e2 : l.reverse ++ b :: suf = (b :: l).reverse ++ suf := by simp
    have e3 : 1 + 1 + (2 * l.length + 1) = 2 * (b :: l).length + 1 := by simp only [List.length_cons]; omega
    rw [e2, e3] at h
    exact h
end Groundwork.Host
