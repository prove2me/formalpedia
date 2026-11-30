-- Prove2me | Definitions.hex_a0.hex_ad.Def_VariableBound_Paper_Rename_Math
-- name    : VariableBound_Paper_Rename_Math
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-04T22:33:13.793795+00:00
-- url     : https://prove2.me/theorems/a0ad59ac-6a2f-4899-ac45-e60deb28ae74
-- title:
--   Math
-- statement:
--   Definitions and structural lemmas for Math, from Anthropic’s pinned ETH development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/variables/VariableBound/Paper/Rename/Math.lean

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_29.hex_9d.Def_MainTheoremFormsStatement
import Definitions.hex_51.hex_e3.Def_VariableBound_Paper_Rename_Defs
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.List.Dedup
import Mathlib.Logic.Equiv.Prod
import Theorems.hex_5b.hex_3c.Thm_Groundwork_Host_upd_none
import Theorems.hex_c2.hex_4d.Thm_Groundwork_Host_withIO_none
import Theorems.hex_69.hex_76.Thm_Groundwork_Host_withIO_some
import Theorems.hex_c4.hex_a6.Thm_Groundwork_PolyT_filterMap
import Theorems.hex_df.hex_ff.Thm_Groundwork_PolyT_idxOf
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
attribute [local fun_prop] Groundwork.PolyT.filterMap
attribute [local fun_prop] Groundwork.PolyT.idxOf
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
@[expose] section
namespace VariableBound.Rename
open Groundwork Groundwork.Prog Groundwork.Decode PaddedDescent.F ClauseBound.Alg MainTheoremForms
open Sat3 (CNF)
theorem mem_occL {ψ : Fml} {v : ℕ} : v ∈ occL ψ ↔ ∃ C ∈ ψ, ∃ l ∈ C, l.1 = v := by
  simp only [occL, List.mem_dedup, List.mem_flatMap, List.mem_map]
theorem nodup_occL (ψ : Fml) : (occL ψ).Nodup := List.nodup_dedup _
variable {N : ℕ} (φ : CNF N)
theorem val_mem_occL {i : Fin N} : i.val ∈ occL (toN φ) ↔ Occurs φ i := by
  rw [mem_occL]
  constructor
  · rintro ⟨C, hC, l, hl, h⟩
    obtain ⟨C', hC', rfl⟩ := List.mem_map.1 hC
    obtain ⟨l', hl', rfl⟩ := List.mem_map.1 hl
    exact ⟨C', hC', l', hl', Fin.ext h⟩
  · rintro ⟨C, hC, l, hl, h⟩
    exact ⟨_, List.mem_map_of_mem hC, _, List.mem_map_of_mem hl, congrArg Fin.val h⟩
theorem exists_of_mem_occL {v : ℕ} (h : v ∈ occL (toN φ)) : ∃ i : Fin N, i.val = v ∧ Occurs φ i := by
  obtain ⟨C, hC, l, hl, rfl⟩ := mem_occL.1 h
  obtain ⟨C', hC', rfl⟩ := List.mem_map.1 hC
  obtain ⟨l', hl', rfl⟩ := List.mem_map.1 hl
  exact ⟨l'.1, rfl, C', hC', l', hl', rfl⟩
def pos0 (i : {i : Fin N // Occurs φ i}) : Fin (occL (toN φ)).length :=
  ⟨(occL (toN φ)).idxOf i.1.val, List.idxOf_lt_length_iff.2 ((val_mem_occL φ).2 i.2)⟩
theorem pos0_bijective : Function.Bijective (pos0 φ) := by
  constructor
  · intro i j h
    have h' : (occL (toN φ)).idxOf i.1.val = (occL (toN φ)).idxOf j.1.val := congrArg Fin.val h
    exact Subtype.ext (Fin.ext ((List.idxOf_inj ((val_mem_occL φ).2 i.2)).1 h'))
  · intro j
    obtain ⟨i, hi, ho⟩ := exists_of_mem_occL φ (List.getElem_mem j.2)
    refine ⟨⟨i, ho⟩, Fin.ext ?_⟩
    simp only [pos0, hi]
    exact (nodup_occL _).idxOf_getElem j.1 j.2
theorem length_occL : (occL (toN φ)).length = numOcc φ := by
  rw [numOcc, Nat.card_congr (Equiv.ofBijective _ (pos0_bijective φ)), Nat.card_eq_fintype_card, Fintype.card_fin]
noncomputable def pos : {i : Fin N // Occurs φ i} ≃ Fin (numOcc φ) :=
  (Equiv.ofBijective _ (pos0_bijective φ)).trans (finCongr (length_occL φ))
open Classical in
/-- φ with the variables that occur renamed to 0, …, n − 1. -/
noncomputable def ren : CNF (numOcc φ) :=
  φ.map fun C => C.filterMap fun l => if h : Occurs φ l.1 then some (pos φ ⟨l.1, h⟩, l.2) else none
end VariableBound.Rename


