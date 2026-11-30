-- Prove2me | solution 1 for Printed.groupingMachine_computes
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-05T07:52:02.707531+00:00
-- url     : https://prove2.me/submissions/fb5a59b0-2528-4faa-af26-ae936fc6be01

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_5c.hex_a0.Def_Printed_GroupingEntry
import Definitions.hex_2f.hex_4a.Def_QueryMachines_CombRuns
import Definitions.hex_3b.hex_6f.Def_Eight_ViaGrouping_Main
import Mathlib.Tactic
import Definitions.hex_51.hex_ef.Def_Printed_GroupingRun
import Theorems.hex_1a.hex_18.Thm_Printed_optBind_within
import Theorems.hex_16.hex_15.Thm_Printed_bitsOut_le_Bp
import Theorems.hex_f7.hex_f6.Thm_Printed_poly_le_three
import Theorems.hex_be.hex_b5.Thm_Printed_run_clique_within
import Theorems.hex_76.hex_a8.Thm_Eight_SecNetworks_L_le
import Theorems.hex_41.hex_a3.Thm_Eight_SecNetworks_U_le
import Theorems.hex_8e.hex_cd.Thm_Eight_ViaGrouping_Cost_base_le
import Theorems.hex_5f.hex_d2.Thm_Eight_ViaGrouping_Cost_bound_follows
import Theorems.hex_0c.hex_73.Thm_Eight_ViaGrouping_Y_le_of_good
import Theorems.hex_e6.hex_1d.Thm_Eight_ViaGrouping_exponent_eq
import Theorems.hex_5b.hex_3c.Thm_Groundwork_Host_upd_none
import Theorems.hex_c2.hex_4d.Thm_Groundwork_Host_withIO_none
import Theorems.hex_69.hex_76.Thm_Groundwork_Host_withIO_some
import Theorems.hex_33.hex_b3.Thm_Groundwork_Prog_Evaluator_Correct_mono
import Theorems.hex_3f.hex_fb.Thm_Groundwork_Prog_PNet_Presents_mono
import Theorems.hex_24.hex_b0.Thm_Groundwork_Stepped_Reaches_mono
import Theorems.hex_5c.hex_d1.Thm_Groundwork_Stepped_Runs_mono
import Theorems.hex_b3.hex_da.Thm_Groundwork_TM_Frag_Within_mono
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
import Theorems.hex_a0.hex_24.Thm_P2M_Groundwork_PolyT_find__e812ffd764ea
import Theorems.hex_4a.hex_62.Thm_Paper_Achievable_mono
import Theorems.hex_47.hex_12.Thm_Printed_AchievedBy_mono
import Theorems.hex_ec.hex_c6.Thm_Printed_size_netInput_le
import Theorems.hex_86.hex_ab.Thm_QueryMachines_QueryMachine_Reaches_mono
import Theorems.hex_98.hex_b7.Thm_QueryMachines_QueryMachine_Runs_mono
import Theorems.hex_67.hex_cb.Thm_QueryMachines_QueryMachine_WithinFrom_mono
import Theorems.hex_73.hex_a2.Thm_QueryMachines_QueryMachine_Within_mono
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
import Theorems.hex_fd.hex_05.Thm_Sat3_DecidesTM_mono
import Theorems.hex_ec.hex_f1.Thm_Sat3_InRateTM_mono
import Theorems.hex_0f.hex_20.Thm_Sat3_InTimeTM_mono
import Theorems.hex_b5.hex_39.Thm_SingleBitPieces_exponent_eq
attribute [local fun_prop] P2M_Groundwork_PolyT_find__e812ffd764ea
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
open Printed
open Finset Groundwork Groundwork.Prog Groundwork.Prog.NetE Eight Eight.SecNetworks Eight.ViaGrouping QueryMachines QueryMachines.QueryMachine
namespace Printed
theorem _root_.solution (hStops : Exits.StSearchStops) (hE : StEntryCost) (hV : Value.StValueEqualsZ) (hSub : StSubst) {K g : ℕ} {e : ℝ} {M : CliqueMachine} {Cc : ℕ} (hK0 : 0 < K) (hg : 0 < g) (h0 : 0 ≤ e)
    (hM : AchievedBy M Cc K e)
    (hS : ∀ (N : Net g) (P B : ℕ), N.Is P B → ∃ x < K ^ g, (List.range (K ^ g)).find? (fun x => goodP K g (asked.close (netOracle N)) (netInput N P B, x)) = some x ∧ Good N.c P (Paper.grouping (g := g) hK0 x)) :
    ∃ C₁ : ℕ, ComputesNetworks (groupingMachine K g M) C₁ g K e := by
  -- the constants
  obtain ⟨c₁, hc₁⟩ := hE K g
  obtain ⟨A1, hA1⟩ := Cost.bound_follows (K := K) (g := g) Cc (c₁ + 2) (2 * K ^ g + 1) hK0 hg h0
  obtain ⟨D, hD⟩ : ∃ D, D = 4 * g ^ 2 + 6 * g + 6 := ⟨_, rfl⟩
  obtain ⟨sx, hsx⟩ : ∃ sx, sx = size (K ^ g) := ⟨_, rfl⟩
  obtain ⟨G, hG⟩ : ∃ G, G = 4 * g + g ^ 2 := ⟨_, rfl⟩
  obtain ⟨A2, hA2⟩ : ∃ A2, A2 = (5 * D + 5 * sx + 13) + Cc * G ^ Cc + c₁ + Cc := ⟨_, rfl⟩
  refine ⟨max A1 A2, fun N P B τ hN hτ => ?_⟩
  have hP := hN.P_pos
  have hU := U_le hN
  -- fix the first good grouping, number x
  obtain ⟨x, hxlt, hfind, hgood⟩ := hS N P B hN
  have hsearch : (Exits.search K g asked.under).Runs (netInput N P B) (2 * (x + 1)) (4 * (size (netInput N P B) + size (K ^ g)) + 10) (some x) :=
    hStops K g NetInput (asked.close (netOracle N)) (netInput N P B) x hfind
  -- the cost of one entry; the run of the algorithm for (K, e)
  have hLle : Paper.groupedLength K g N.U P ≤ 2 * (g * P) := L_le hK0 hg hP hU
  obtain ⟨TM, hrun, hTM⟩ := run_clique_within hV hSub hK0 hg hM hN hgood
    (hc₁ hK0 hg N P B τ hN hτ x hxlt _ hLle hgood.G1 fun γ γ' hne => Y_le_of_good hK0 hgood hne)
  have hall := optBind_within (dflt := zeroOf) hsearch hrun
  obtain ⟨n, hn⟩ : ∃ n, n = 2 ^ (P * (2 * g / K)) := ⟨_, rfl⟩
  rw [← hn] at hall
  have hn1 : 1 ≤ n := hn ▸ Nat.one_le_two_pow
  have hBB := bitsOut_le_Bp hK0 g P B
  refine ⟨2 * (x + 1) + 1 + TM * (c₁ * n * τ + 2), hall.mono le_rfl ?_, ?_⟩
  · -- the sizes of the states
    have hs := size_netInput_le N hN
    rw [← hD] at hs
    have hbase := Cost.base_le N.U P B hK0 hg hP hU
    rw [← hG] at hbase
    obtain ⟨X, hX⟩ : ∃ X, X = P + B := ⟨_, rfl⟩
    rw [← hX] at hs hbase ⊢
    have hX1 : 1 ≤ X := by omega
    have hx : size x ≤ sx := by
      rw [hsx]
      simp only [size_nat]
      exact Nat.succ_le_succ (Nat.size_le_size hxlt.le)
    have a2 : Cc * (bitsOut K g P B + Paper.groupedLength K g N.U P) ^ Cc ≤ Cc * G ^ Cc * X ^ Cc := by
      rw [Nat.mul_assoc, ← Nat.mul_pow]
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
    have a3 : (5 * D + 5 * sx + 13) * X = 5 * (D * X) + (5 * sx + 13) * X := by ring
    have a4 : (5 * sx + 13) * 1 ≤ (5 * sx + 13) * X := Nat.mul_le_mul_left _ hX1
    have a5 := poly_le_three (D := 5 * D + 5 * sx + 13) (M := Cc * G ^ Cc) (M' := c₁) (k := Cc) (k' := c₁) (c := A2) hX1 (by omega) (by omega) (by omega) (by omega)
    have a6 : A2 * X ^ A2 ≤ max A1 A2 * X ^ max A1 A2 := Nat.mul_le_mul (le_max_right _ _) (Nat.pow_le_pow_right hX1 (le_max_right _ _))
    have e : size (netInput N P B, x) = size (netInput N P B) + size x := rfl
    rw [e, ← hsx]
    generalize size (netInput N P B) = sc at hs ⊢
    omega
  · -- the bound follows
    have hTE : ((TM * ((c₁ + 2) * 2 ^ (P * (2 * g / K)) * τ) : ℕ) : ℝ) ≤ Cc * (2 : ℝ) ^ (e * (K : ℝ) ^ 2 * (Paper.groupedLength K g N.U P : ℝ)) *
        ((Cost.Bp K g P B : ℝ) + (Paper.groupedLength K g N.U P : ℝ)) ^ Cc * (((c₁ + 2) * 2 ^ (P * (2 * g / K)) * τ : ℕ) : ℝ) := by
      rw [Nat.cast_mul]
      refine mul_le_mul_of_nonneg_right (hTM.trans ?_) (Nat.cast_nonneg _)
      have hBB' : (bitsOut K g P B : ℝ) ≤ (Cost.Bp K g P B : ℝ) := by exact_mod_cast hBB
      gcongr
    have hT : 2 * (x + 1) + 1 + TM * (c₁ * n * τ + 2) ≤ 2 * K ^ g + 1 + TM * ((c₁ + 2) * 2 ^ (P * (2 * g / K)) * τ) := by
      rw [← hn]
      have b1 : c₁ * n * τ + 2 ≤ (c₁ + 2) * n * τ := by
        have : (c₁ + 2) * n * τ = c₁ * n * τ + 2 * (n * τ) := by ring
        have : 1 ≤ n * τ := Nat.mul_pos hn1 hτ
        omega
      have b2 := Nat.mul_le_mul_left TM b1
      omega
    have hfin := hA1 P B τ N.U _ _ hP hτ hU hTE hT
    rw [exponent_eq] at hfin
    refine hfin.trans ?_
    have hY : (1 : ℝ) ≤ (P : ℝ) + B := by exact_mod_cast (by omega : 1 ≤ P + B)
    have hAm : (A1 : ℝ) ≤ ((max A1 A2 : ℕ) : ℝ) := by exact_mod_cast le_max_left _ _
    have hYp : ((P : ℝ) + B) ^ A1 ≤ ((P : ℝ) + B) ^ (max A1 A2) := pow_le_pow_right₀ hY (le_max_left _ _)
    gcongr
end Printed
