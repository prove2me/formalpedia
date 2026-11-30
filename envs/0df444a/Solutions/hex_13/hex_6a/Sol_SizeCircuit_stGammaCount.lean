-- Prove2me | solution 1 for SizeCircuit.stGammaCount
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-05T11:16:41.944546+00:00
-- url     : https://prove2.me/submissions/55e438f0-f59f-4027-92d3-e41ed4af8f24

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_8f.hex_d2.Def_SizeCircuit_Defs
import Definitions.hex_54.hex_f4.Def_CircuitLowerBound_Circ_Blocks
import Definitions.hex_9f.hex_4d.Def_SizeCircuit_General
import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic
import Definitions.hex_49.hex_a2.Def_SizeCircuit_Gamma
import Theorems.hex_9d.hex_e9.Thm_SizeCircuit_stGamma
import Theorems.hex_85.hex_fb.Thm_SizeCircuit_holds_restrict
import Theorems.hex_2b.hex_0b.Thm_CountKSat_StepCount_holds_append
import Theorems.hex_5b.hex_3c.Thm_Groundwork_Host_upd_none
import Theorems.hex_c2.hex_4d.Thm_Groundwork_Host_withIO_none
import Theorems.hex_69.hex_76.Thm_Groundwork_Host_withIO_some
import Theorems.hex_f6.hex_ab.Thm_Groundwork_PolyT_filter
import Theorems.hex_77.hex_da.Thm_Groundwork_PolyT_length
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
import Theorems.hex_84.hex_7b.Thm_SizeCircuit_holds_append
attribute [local fun_prop] Groundwork.PolyT.filter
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
open SizeCircuit
open Groundwork Groundwork.Prog CountKSat GraphProblems CircuitLowerBound CircuitLowerBound.Blocks ENP
namespace SizeCircuit
theorem _root_.solution : StGammaCount := by
  intro gates a hT n s ψ hψ
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have e1 : numVars gates 0 s = 0 := if_pos rfl
    have e2 : gamma gates 0 s = if s = 0 then [] else [[]] := if_pos rfl
    have hcard : ∀ x : Fin 0 → Bool, (Finset.univ.filter fun i => x i = true).card = 0 := fun x => by simp
    rw [e1, e2]
    unfold cntN cntS
    refine congrArg Finset.card (Finset.filter_congr fun x _ => ?_)
    rw [hcard x]
    by_cases hs : s = 0
    · rw [if_pos hs, List.append_nil]
      exact ⟨fun h => ⟨h, hs.symm⟩, fun h => h.1⟩
    · rw [if_neg hs]
      constructor
      · intro h
        obtain ⟨l, hl, -⟩ := h [] (by simp)
        exact absurd hl List.not_mem_nil
      · rintro ⟨-, h⟩
        exact absurd h.symm hs
  · have e1 : numVars gates n s = n + (gates n s).length := if_neg (by omega)
    have e2 : gamma gates n s = formulaOf n (gates n s) := if_neg (by omega)
    obtain ⟨-, -, -, hx⟩ := stGamma gates a hT n s hn
    rw [e1, e2]
    unfold cntN cntS
    have hsize : ∀ b : Fin (n + (gates n s).length) → Bool, Holds (ext b) (formulaOf n (gates n s)) →
        (Finset.univ.filter fun i => b (Fin.castAdd (gates n s).length i) = true).card = s := by
      intro b hb
      by_contra hne
      exact (hx fun i => b (Fin.castAdd (gates n s).length i)).2 hne ⟨b, fun _ => rfl, hb⟩
    refine Finset.card_bij (fun b _ => fun i => b (Fin.castAdd (gates n s).length i)) ?_ ?_ ?_
    · intro b hb
      obtain ⟨h1, h2⟩ := (holds_append _ _ _).1 (Finset.mem_filter.1 hb).2
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _, (holds_restrict b _ (fun _ => rfl) hψ).1 h1, hsize b h2⟩
    · intro b hb b' hb' e
      have h2 := ((holds_append _ _ _).1 (Finset.mem_filter.1 hb).2).2
      have h2' := ((holds_append _ _ _).1 (Finset.mem_filter.1 hb').2).2
      obtain ⟨b0, -, hu⟩ := (hx fun i => b (Fin.castAdd (gates n s).length i)).1 (hsize b h2)
      exact (hu b ⟨fun _ => rfl, h2⟩).trans (hu b' ⟨fun i => (congrFun e i).symm, h2'⟩).symm
    · intro x hxm
      obtain ⟨-, h1, h2⟩ := Finset.mem_filter.1 hxm
      obtain ⟨b, ⟨hb, hH⟩, -⟩ := (hx x).1 h2
      exact ⟨b, Finset.mem_filter.2 ⟨Finset.mem_univ _, (holds_append _ _ _).2 ⟨(holds_restrict b x hb hψ).2 h1, hH⟩⟩, funext hb⟩
end SizeCircuit
