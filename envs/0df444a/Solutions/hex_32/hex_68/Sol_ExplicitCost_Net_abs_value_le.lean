-- Prove2me | solution 1 for ExplicitCost.Net.abs_value_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-05T07:24:52.532084+00:00
-- url     : https://prove2.me/submissions/c6f2b936-69c2-4129-b1b7-1be11a755d7a

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_58.hex_d7.Def_CountedRecursion_SquareGrid
import Definitions.hex_07.hex_7b.Def_ClauseBound_Alg_Level
import Mathlib.Tactic
import Definitions.hex_76.hex_1e.Def_CountedRecursion_CliqueReads
import Theorems.hex_29.hex_43.Thm_ClauseBound_Alg_Level_card_add_card_pairs_le
import Theorems.hex_5b.hex_3c.Thm_Groundwork_Host_upd_none
import Theorems.hex_c2.hex_4d.Thm_Groundwork_Host_withIO_none
import Theorems.hex_69.hex_76.Thm_Groundwork_Host_withIO_some
import Theorems.hex_9e.hex_e8.Thm_Groundwork_PolyT_congr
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
import Theorems.hex_69.hex_a4.Thm_Groundwork_card_words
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
import Theorems.hex_61.hex_bc.Thm_QueryMachines_QueryMachine_close_bind
import Theorems.hex_12.hex_c1.Thm_QueryMachines_QueryMachine_close_both
import Theorems.hex_35.hex_c8.Thm_QueryMachines_QueryMachine_close_branch
import Theorems.hex_de.hex_be.Thm_QueryMachines_QueryMachine_close_const
import Theorems.hex_87.hex_71.Thm_QueryMachines_QueryMachine_close_foldRange
import Theorems.hex_73.hex_a7.Thm_QueryMachines_QueryMachine_close_foldWhile
import Theorems.hex_b0.hex_35.Thm_QueryMachines_QueryMachine_close_gated
import Theorems.hex_88.hex_da.Thm_QueryMachines_QueryMachine_close_ite
import Theorems.hex_18.hex_5e.Thm_QueryMachines_QueryMachine_close_lift
import Theorems.hex_e2.hex_21.Thm_QueryMachines_QueryMachine_close_mapAsk
import Theorems.hex_ac.hex_74.Thm_QueryMachines_QueryMachine_close_mapIn
import Theorems.hex_81.hex_ff.Thm_QueryMachines_QueryMachine_close_mapOut
import Theorems.hex_65.hex_91.Thm_QueryMachines_QueryMachine_close_optBind
import Theorems.hex_10.hex_54.Thm_QueryMachines_QueryMachine_close_prodRange
import Theorems.hex_8c.hex_24.Thm_QueryMachines_QueryMachine_close_query
import Theorems.hex_bd.hex_86.Thm_QueryMachines_QueryMachine_close_subst
import Theorems.hex_06.hex_b8.Thm_QueryMachines_QueryMachine_close_sumRange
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
attribute [local simp] QueryMachines.QueryMachine.close_bind
attribute [local simp] QueryMachines.QueryMachine.close_both
attribute [local simp] QueryMachines.QueryMachine.close_branch
attribute [local simp] QueryMachines.QueryMachine.close_const
attribute [local simp] QueryMachines.QueryMachine.close_foldRange
attribute [local simp] QueryMachines.QueryMachine.close_foldWhile
attribute [local simp] QueryMachines.QueryMachine.close_gated
attribute [local simp] QueryMachines.QueryMachine.close_ite
attribute [local simp] QueryMachines.QueryMachine.close_lift
attribute [local simp] QueryMachines.QueryMachine.close_mapAsk
attribute [local simp] QueryMachines.QueryMachine.close_mapIn
attribute [local simp] QueryMachines.QueryMachine.close_mapOut
attribute [local simp] QueryMachines.QueryMachine.close_optBind
attribute [local simp] QueryMachines.QueryMachine.close_prodRange
attribute [local simp] QueryMachines.QueryMachine.close_query
attribute [local simp] QueryMachines.QueryMachine.close_subst
attribute [local simp] QueryMachines.QueryMachine.close_sumRange



set_option autoImplicit false
section
section
open ExplicitCost
open Finset Groundwork Groundwork.Prog Groundwork.Prog.NetE Groundwork.Grid PaddedDescent.F ClauseBound.Alg ClauseBound.Alg.GridNet Eight Eight.SecNetworks Eight.Level Eight.ViaGrouping Paper QueryMachines Printed
namespace ExplicitCost
namespace Net
theorem _root_.solution {g : ℕ} (N : Net g) {P B : ℕ} (h : N.Is P B) : |N.value| ≤ 2 ^ (g * P + g * g * B) := by
  unfold Net.value
  have hW : ∀ z ∈ Fintype.piFinset N.S, |∏ a, N.W a (z a)| ≤ (2 ^ B) ^ g := by
    intro z hz
    rw [Finset.abs_prod]
    calc _ ≤ ∏ _a : Fin g, (2 : ℤ) ^ B := Finset.prod_le_prod (fun _ _ => abs_nonneg _) fun a _ => (h.ii_W a _ (Fintype.mem_piFinset.1 hz a)).le
      _ = _ := by rw [Finset.prod_const, card_univ, Fintype.card_fin]
  have hΨ : ∀ z ∈ Fintype.piFinset N.S, |∏ p ∈ pairs (Fin g), N.Ψ p.1 p.2 (z p.1) (z p.2)| ≤ (2 ^ B) ^ #(pairs (Fin g)) := by
    intro z hz
    rw [Finset.abs_prod]
    calc _ ≤ ∏ _p ∈ pairs (Fin g), (2 : ℤ) ^ B := Finset.prod_le_prod (fun _ _ => abs_nonneg _) fun p hp =>
          (h.ii_Ψ _ _ (ne_of_lt (by simpa [pairs] using hp)) _ (Fintype.mem_piFinset.1 hz _) _ (Fintype.mem_piFinset.1 hz _)).le
      _ = ((2 : ℤ) ^ B) ^ #(pairs (Fin g)) := by rw [Finset.prod_const]
  have hS : (#(Fintype.piFinset N.S) : ℤ) ≤ (2 ^ P) ^ g := by
    rw [Fintype.card_piFinset]
    have h1 : ∀ a, #(N.S a) ≤ 2 ^ P := fun a => by
      have h2 : N.S a ⊆ words (N.len a) := fun z hz => mem_words.2 (h.len_S a z hz)
      calc #(N.S a) ≤ #(words (N.len a)) := Finset.card_le_card h2
        _ = 2 ^ N.len a := card_words _
        _ ≤ 2 ^ P := Nat.pow_le_pow_right (by norm_num) (h.len_le a)
    have : ∏ a, #(N.S a) ≤ ∏ _a : Fin g, 2 ^ P := Finset.prod_le_prod (fun _ _ => Nat.zero_le _) fun a _ => h1 a
    rw [Finset.prod_const, card_univ, Fintype.card_fin] at this
    exact_mod_cast this
  have hc := ClauseBound.Alg.Level.card_add_card_pairs_le (Fin g)
  rw [Fintype.card_fin] at hc
  calc _ ≤ ∑ z ∈ Fintype.piFinset N.S, |(∏ a, N.W a (z a)) * ∏ p ∈ pairs (Fin g), N.Ψ p.1 p.2 (z p.1) (z p.2)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _z ∈ Fintype.piFinset N.S, ((2 : ℤ) ^ B) ^ g * ((2 : ℤ) ^ B) ^ #(pairs (Fin g)) := by
        refine Finset.sum_le_sum fun z hz => ?_
        rw [abs_mul]
        exact mul_le_mul (hW z hz) (hΨ z hz) (abs_nonneg _) (by positivity)
    _ = (#(Fintype.piFinset N.S) : ℤ) * (((2 : ℤ) ^ B) ^ g * ((2 : ℤ) ^ B) ^ #(pairs (Fin g))) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (2 ^ P) ^ g * (((2 : ℤ) ^ B) ^ g * ((2 : ℤ) ^ B) ^ #(pairs (Fin g))) := mul_le_mul_of_nonneg_right hS (by positivity)
    _ = 2 ^ (g * P + (g + #(pairs (Fin g))) * B) := by
        rw [← pow_add, ← pow_mul, ← pow_mul, ← pow_add]
        congr 1
        ring
    _ ≤ 2 ^ (g * P + g * g * B) := pow_le_pow_right₀ (by norm_num) (by gcongr)
end Net
end ExplicitCost
