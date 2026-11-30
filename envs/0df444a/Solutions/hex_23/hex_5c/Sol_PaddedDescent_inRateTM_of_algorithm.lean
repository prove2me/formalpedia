-- Prove2me | solution 1 for PaddedDescent.inRateTM_of_algorithm
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-04T20:54:04.161938+00:00
-- url     : https://prove2.me/submissions/96e7ce7f-7e84-4257-9365-10747bc2ac37

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_d4.hex_b0.Def_PaddedDescent_PadRate
import Definitions.hex_b8.hex_d4.Def_PaddedDescent_BrutePad
import Definitions.hex_61.hex_35.Def_ToTuring_Poly_Decode
import Definitions.hex_bf.hex_57.Def_PaddedDescent_Reduce
import Theorems.hex_17.hex_a3.Thm_PaddedDescent_eOf_polyT
import Theorems.hex_ed.hex_73.Thm_PaddedDescent_eOf_enc
import Theorems.hex_57.hex_b4.Thm_PaddedDescent_le_padLog
import Theorems.hex_5d.hex_42.Thm_PaddedDescent_withBrute_polyT
import Theorems.hex_5b.hex_3c.Thm_Groundwork_Host_upd_none
import Theorems.hex_c2.hex_4d.Thm_Groundwork_Host_withIO_none
import Theorems.hex_69.hex_76.Thm_Groundwork_Host_withIO_some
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
import Theorems.hex_2f.hex_a2.Thm_PaddedDescent_bruteA_enc_of_le
import Theorems.hex_df.hex_98.Thm_PaddedDescent_inRateTM_of_padded
import Theorems.hex_16.hex_4f.Thm_PaddedDescent_nOf_enc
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
open PaddedDescent
open Groundwork Groundwork.Decode Sat3 Turing
namespace PaddedDescent
theorem _root_.solution (C₀ s₀ : ℕ) (hC : 2 ^ s₀ ≤ C₀) {A : List Bool × List Unit → Bool} (hA : PolyT A)
    (h : ∀ (n : ℕ) (φ : CNF n), Is3CNF φ → s₀ ≤ sOf n → (A (enc φ, pad (padLog C₀ n)) = true ↔ Satisfiable φ)) :
    InRateTM (3 / 19) := by
  refine inRateTM_of_padded (eOf_polyT C₀) (withBrute_polyT s₀ hA) C₀ fun n φ h3 => ?_
  rw [eOf_enc C₀ h3]
  refine ⟨le_rfl, ?_⟩
  by_cases hs : sOf n < s₀
  · have e1 : withBrute s₀ A (enc φ, pad (padLog C₀ n)) = bruteA (enc φ, pad (padLog C₀ n)) := by
      simp [withBrute, nOf_enc h3, hs]
    rw [e1]
    refine bruteA_enc_of_le h3 ?_
    have h4 : 2 ^ sOf n ≤ C₀ := (Nat.pow_le_pow_right (by norm_num) hs.le).trans hC
    simpa [pad] using Nat.pow_le_pow_right (by norm_num : 0 < 2) (le_padLog h4)
  · have e1 : withBrute s₀ A (enc φ, pad (padLog C₀ n)) = A (enc φ, pad (padLog C₀ n)) := by
      simp [withBrute, nOf_enc h3, hs]
    rw [e1]
    exact h n φ h3 (not_lt.1 hs)
end PaddedDescent
