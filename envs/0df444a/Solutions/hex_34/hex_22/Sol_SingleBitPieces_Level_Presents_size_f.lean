-- Prove2me | solution 1 for SingleBitPieces.Level.Presents.size_f
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-05T04:17:56.150511+00:00
-- url     : https://prove2.me/submissions/fab78062-7344-40fc-a4ae-99186ee9a44d

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_48.hex_6f.Def_Paper_SecCrossing_Crossing
import Definitions.hex_fc.hex_15.Def_PaddedDescent_F_Fuel
import Definitions.hex_44.hex_1f.Def_SingleBitPieces_SecCrossing_PolyA
import Definitions.hex_c1.hex_1c.Def_ToTuring_Lib_Table
import Definitions.hex_92.hex_bc.Def_SingleBitPieces_SecNetworks_LemGrouping
import Definitions.hex_73.hex_1d.Def_Paper_SecLevel_Recursion
import Definitions.hex_91.hex_61.Def_ClauseBound_Alg_Grid
import Mathlib.Tactic
import Definitions.hex_f7.hex_34.Def_SingleBitPieces_Level_Presents
import Theorems.hex_3a.hex_c4.Thm_SingleBitPieces_Level_Presents_size_int_le
import Theorems.hex_5b.hex_3c.Thm_Groundwork_Host_upd_none
import Theorems.hex_c2.hex_4d.Thm_Groundwork_Host_withIO_none
import Theorems.hex_69.hex_76.Thm_Groundwork_Host_withIO_some
import Theorems.hex_77.hex_da.Thm_Groundwork_PolyT_length
import Theorems.hex_cc.hex_67.Thm_Groundwork_Prog_sideA_mul
import Theorems.hex_6f.hex_b7.Thm_Groundwork_Prog_side_size_of
import Theorems.hex_d4.hex_0d.Thm_Groundwork_Prog_size_bools
import Theorems.hex_5d.hex_c0.Thm_Groundwork_Prog_size_nat_le
import Theorems.hex_41.hex_a5.Thm_Groundwork_Prog_size_pattern_le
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
attribute [local fun_prop] Groundwork.PolyT.length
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
open SingleBitPieces SingleBitPieces.Level
open Finset Groundwork Groundwork.Prog Groundwork.Grid PaddedDescent.F ClauseBound.Alg ClauseBound.Alg.GridNet ClauseBound.Alg.GridPresents Stepped
open SingleBitPieces.Level.Presents
namespace SingleBitPieces.Level.Presents
theorem _root_.solution {C : Type} [HasSize C] (g B S lm : ℕ) (hl : 1 ≤ lm) (c : C) {y a b : ℕ} {z θ : List Bool} {v : ℤ}
    (hy : y < (lm + 1) ^ nRect g) (ha : a < g) (hb : b < g) (hz : z.length = g ^ 3 * lm) (hθ : θ.length ≤ g ^ 2 * lm)
    (hv : |v| ≤ 2 ^ (g * B + g ^ 2 * (2 * lm))) :
    max (size ((c, y), ((a, b), (z, θ)))) (size v) + 1 ≤ S + sideA g * (size c + B + lm) ^ sideA g := by
  refine side_size_of ?_
  have h3 := sideA_mul g (size c + B + lm)
  have hY := size_pattern_le hy
  have hV := size_int_le hv
  have e4 : g ^ 4 * (size c + B + lm) = g ^ 4 * size c + g ^ 4 * B + g ^ 4 * lm := by ring
  have e3 : g ^ 3 * (size c + B + lm) = g ^ 3 * size c + g ^ 3 * B + g ^ 3 * lm := by ring
  have e2 : g ^ 2 * (size c + B + lm) = g ^ 2 * size c + g ^ 2 * B + g ^ 2 * lm := by ring
  have e1 : g * (size c + B + lm) = g * size c + g * B + g * lm := by ring
  have e0 : g ^ 2 * (2 * lm) = 2 * (g ^ 2 * lm) := by ring
  have hg : g ≤ g * lm := Nat.le_mul_of_pos_right _ hl
  have s1 := size_nat_le a
  have s2 := size_nat_le b
  clear hv hy
  have hq : size ((c, y), ((a, b), (z, θ))) + 1 ≤ S + sideA g * (size c + B + lm) := by
    simp only [size_prod, size_bools, hz]
    omega
  have hw : size v + 1 ≤ S + sideA g * (size c + B + lm) := by omega
  exact Nat.succ_le_of_lt (max_lt (Nat.lt_of_succ_le hq) (Nat.lt_of_succ_le hw))
end SingleBitPieces.Level.Presents
