-- Prove2me | solution 1 for Coding.stOccNet
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-05T10:22:48.770198+00:00
-- url     : https://prove2.me/submissions/77e22da8-f916-4044-b356-15b773843053

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_08.hex_69.Def_Coding_OccLinks
import Definitions.hex_34.hex_94.Def_StepMachines_Prog_CountNet
import Definitions.hex_34.hex_94.Def_StepMachines_Prog_CountNet
import Definitions.hex_55.hex_4f.Def_Eight_ViaGrouping_SatPsi
import Mathlib.Tactic.Ring
import Definitions.hex_67.hex_a8.Def_Coding_Occ
import Theorems.hex_5f.hex_09.Thm_Coding_length_padOcc
import Theorems.hex_e7.hex_11.Thm_Coding_zero_padOcc
import Theorems.hex_76.hex_a5.Thm_Coding_exists_padOcc
import Theorems.hex_1d.hex_49.Thm_Coding_padOcc_inj
import Theorems.hex_f6.hex_ce.Thm_Coding_clauses_iff
import Theorems.hex_54.hex_ce.Thm_Coding_inside_iff
import Theorems.hex_ce.hex_80.Thm_Coding_restr_padOcc
import Theorems.hex_e3.hex_60.Thm_Coding_capF_eq
import Theorems.hex_c5.hex_b6.Thm_Eight_ViaGrouping_satF_eq
import Theorems.hex_4e.hex_a3.Thm_Eight_ViaGrouping_satPsi_eq
import Theorems.hex_ba.hex_1d.Thm_Groundwork_Grid_boole_congr
import Theorems.hex_5b.hex_3c.Thm_Groundwork_Host_upd_none
import Theorems.hex_c2.hex_4d.Thm_Groundwork_Host_withIO_none
import Theorems.hex_69.hex_76.Thm_Groundwork_Host_withIO_some
import Theorems.hex_cc.hex_2e.Thm_Groundwork_PolyT_all
import Theorems.hex_01.hex_88.Thm_Groundwork_Prog_Count_boole_congr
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
attribute [local fun_prop] Groundwork.PolyT.all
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
open Coding
open Finset Groundwork Groundwork.Prog Groundwork.Prog.Count Eight.SecNetworks Eight.ViaGrouping
variable {g : ℕ} {Φ : Fml}
namespace Coding
theorem _root_.solution : StOccNet := by
  intro g Φ hg h3
  refine ⟨fun a z _ => ?_, fun a z hz z' hz' h => ?_, fun a y hy hno => ?_, fun a z _ => ?_, fun a b hab z _ z' _ => ?_, fun a b _ => ?_, fun a b hab z _ θ hθ => ?_⟩
  · exact mem_words.2 (length_padOcc a z)
  · exact padOcc_inj h3 a (mem_words.1 hz) (mem_words.1 hz') h
  · change wF g 3 (Φ, (a.val, y)) = 0
    unfold wF
    rw [if_neg]
    intro hc
    simp only [Bool.and_eq_true] at hc
    obtain ⟨z, hz, hzy⟩ := exists_padOcc hg a (mem_words.1 hy) hc.1.1
    exact hno z (mem_words.2 hz) hzy
  · change wF g 3 (Φ, (a.val, padOcc g Φ a z)) = _
    unfold wF occNet
    refine boole_congr ?_
    simp only [Bool.and_eq_true]
    exact ⟨fun h => ⟨(clauses_iff hg h3 a z).1 h.1.2, (inside_iff hg h3 a z).1 h.2⟩, fun h => ⟨⟨zero_padOcc hg a z, (clauses_iff hg h3 a z).2 h.1⟩, (inside_iff hg h3 a z).2 h.2⟩⟩
  · change (wordNet g 3 Φ).Ψ a b (padOcc g Φ a z) (padOcc g Φ b z') = if restrict g Φ a.val b.val z = restrict g Φ b.val a.val z' then 1 else 0
    rw [← satPsi_eq hab, satPsi]
    change (if restr g 3 Φ a.val b.val (padOcc g Φ a z) = restr g 3 Φ b.val a.val (padOcc g Φ b z') then (1 : ℤ) else 0) = _
    rw [restr_padOcc hg h3 hab, restr_padOcc hg h3 hab.symm]
  · exact capF_eq hg h3 a.val b.val
  · change fF g 3 (Φ, ((a.val, b.val), (padOcc g Φ a z, θ))) = if restrict g Φ a.val b.val z = θ then 1 else 0
    rw [satF_eq a.val b.val _ ((mem_words.1 hθ).trans (capF_eq hg h3 a.val b.val).symm), restr_padOcc hg h3 hab]
end Coding
