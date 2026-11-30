-- Prove2me | Definitions.hex_2a.hex_c1.Def_Occ_Main
-- name    : Occ_Main
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-04T22:43:54.867272+00:00
-- url     : https://prove2.me/theorems/2ac1c707-5251-4b20-8d22-e19932471c18
-- title:
--   Main
-- statement:
--   Definitions and structural lemmas for Main, from Anthropic’s pinned ETH development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/consequences/Occ/Main.lean

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_48.hex_6d.Def_Occ_Defs
import Definitions.hex_2f.hex_44.Def_GraphProblems_Engine
import Definitions.hex_58.hex_79.Def_CountKSat_InOut
import Definitions.hex_a0.hex_ad.Def_VariableBound_Paper_Rename_Math
import Definitions.hex_24.hex_a5.Def_ToTuring_Lib_List3
import Definitions.hex_ef.hex_a9.Def_ToTuring_Lib_Unary
import Definitions.hex_06.hex_23.Def_ToTuring_Lib_Int
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Data.Fintype.Pi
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
@[expose] section
namespace Occ
open Groundwork Groundwork.Prog CountKSat
theorem mem_occurring {Φ : Fml} {v : ℕ} : v ∈ Eight.occurring Φ ↔ ∃ C ∈ Φ, ∃ l ∈ C, l.1 = v := by
  simp only [Eight.occurring, List.mem_toFinset, List.mem_map, List.mem_flatten]
  constructor
  · rintro ⟨l, ⟨C, hC, hl⟩, rfl⟩
    exact ⟨C, hC, l, hl, rfl⟩
  · rintro ⟨C, hC, l, hl, rfl⟩
    exact ⟨l, ⟨C, hC, hl⟩, rfl⟩
theorem lt_of_mem_occurring {n : ℕ} {Φ : Fml} (h : Below n Φ) {v : ℕ} (hv : v ∈ Eight.occurring Φ) : v < n := by
  obtain ⟨C, hC, l, hl, rfl⟩ := mem_occurring.1 hv
  exact h C hC l hl
theorem below_toN {N : ℕ} (φ : Sat3.CNF N) : Below N (Decode.toN φ) := by
  intro C' hC' l' hl'
  obtain ⟨C, -, rfl⟩ := List.mem_map.1 hC'
  obtain ⟨l, -, rfl⟩ := List.mem_map.1 hl'
  exact l.1.2
theorem val_mem_occurring {N : ℕ} (φ : Sat3.CNF N) (i : Fin N) : i.val ∈ Eight.occurring (Decode.toN φ) ↔ MainTheoremForms.Occurs φ i := by
  rw [mem_occurring]
  constructor
  · rintro ⟨C', hC', l', hl', h⟩
    obtain ⟨C, hC, rfl⟩ := List.mem_map.1 hC'
    obtain ⟨l, hl, rfl⟩ := List.mem_map.1 hl'
    exact ⟨C, hC, l, hl, Fin.ext h⟩
  · rintro ⟨C, hC, l, hl, rfl⟩
    exact ⟨_, List.mem_map_of_mem hC, _, List.mem_map_of_mem hl, rfl⟩
def occEquiv {N : ℕ} (φ : Sat3.CNF N) : {v : ℕ // v ∈ Eight.occurring (Decode.toN φ)} ≃ {i : Fin N // MainTheoremForms.Occurs φ i} where
  toFun v := ⟨⟨v.1, lt_of_mem_occurring (below_toN φ) v.2⟩, (val_mem_occurring φ _).1 v.2⟩
  invFun i := ⟨i.1.val, (val_mem_occurring φ i.1).2 i.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
end Occ


