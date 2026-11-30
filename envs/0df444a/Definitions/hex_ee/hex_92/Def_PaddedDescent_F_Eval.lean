-- Prove2me | Definitions.hex_ee.hex_92.Def_PaddedDescent_F_Eval
-- name    : PaddedDescent_F_Eval
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-04T22:31:07.635468+00:00
-- url     : https://prove2.me/theorems/ee9210bb-0964-489a-a0ca-9ef37ded7d66
-- title:
--   Eval
-- statement:
--   Definitions and structural lemmas for Eval, from Anthropic’s pinned ETH development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/rates/PaddedDescent/F/Eval.lean

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_c5.hex_ad.Def_PaddedDescent_F_Interfaces
import Definitions.hex_42.hex_96.Def_PaddedDescent_F_LenList
import Definitions.hex_fa.hex_d4.Def_StepMachines_Prog_NetVal
import Definitions.hex_78.hex_27.Def_ToTuring_EncLemmas
import Theorems.hex_77.hex_da.Thm_Groundwork_PolyT_length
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
import Theorems.hex_a0.hex_24.Thm_P2M_Groundwork_PolyT_find__e812ffd764ea
attribute [local fun_prop] Groundwork.PolyT.length
attribute [local fun_prop] P2M_Groundwork_PolyT_find__e812ffd764ea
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
namespace PaddedDescent.F.Eval
open Groundwork Groundwork.Prog Groundwork.Prog.NetE
open PaddedDescent.F.Mark (Cl trunc Good nSat occ placeAt placeE layersE Asked MCtx markF markN adm nProf cls WfL)
theorem take_getD_drop {Ls : List Fml} {i : ℕ} (h : i < Ls.length) : Ls.take i ++ Ls.getD i [] :: Ls.drop (i + 1) = Ls := by
  rw [List.getD_eq_getElem _ _ h, ← List.drop_eq_getElem_cons h, List.take_append_drop]
structure Form (k n R c : ℕ) (Ls : List Fml) : Prop where
  layers : Ls.length = R + 1
  wf : WfL k n Ls
  card : Ls.flatten.length = c
theorem Form.placeAt {k n R c : ℕ} {Ls : List Fml} (h : Form k n R c Ls) {C : Cl} (hC : C ≠ [] ∧ C.length ≤ k ∧ ∀ l ∈ C, l.1 < n) {i : ℕ}
    (hi : i < Ls.length) : Form k n R (c + 1) (placeAt Ls C i) := by
  have e := take_getD_drop hi
  refine ⟨?_, ?_, ?_⟩
  · rw [← h.layers]
    conv_rhs => rw [← e]
    simp [Mark.placeAt]
  · intro L hL D hD
    have hmem : ∀ L' ∈ Ls.take i ++ Ls.getD i [] :: Ls.drop (i + 1), ∀ D ∈ L', D ≠ [] ∧ D.length ≤ k ∧ ∀ l ∈ D, l.1 < n := by
      rw [e]; exact h.wf
    simp only [Mark.placeAt, List.mem_append, List.mem_cons] at hL
    rcases hL with hL | rfl | hL
    · exact hmem L (by simp [hL]) D hD
    · rcases List.mem_cons.1 hD with rfl | hD
      · exact hC
      · exact hmem _ (by simp) D hD
    · exact hmem L (by simp [hL]) D hD
  · rw [← h.card]
    conv_rhs => rw [← e]
    simp [Mark.placeAt]
    omega
theorem Form.placeE {k n R c : ℕ} {Ls : List Fml} (h : Form k n R c Ls) (ev : List Fml → ℤ) (w : ℕ) {C : Cl}
    (hC : C ≠ [] ∧ C.length ≤ k ∧ ∀ l ∈ C, l.1 < n) : Form k n R (c + 1) (placeE ev w Ls C) := by
  refine h.placeAt hC ?_
  have hl := h.layers
  cases hf : (List.range (Ls.length - 1)).find? (Mark.dropE ev w Ls C) with
  | none => simp only [Option.getD_none]; omega
  | some i =>
    have := List.mem_range.1 (List.mem_of_find?_eq_some hf)
    simp only [Option.getD_some]
    omega
end PaddedDescent.F.Eval


