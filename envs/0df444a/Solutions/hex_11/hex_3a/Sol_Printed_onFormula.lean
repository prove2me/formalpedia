-- Prove2me | solution 1 for Printed.onFormula
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-05T08:38:13.054057+00:00
-- url     : https://prove2.me/submissions/21a3dd5c-ecbc-4171-b5e3-d13a18a58f5f

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_a4.hex_67.Def_Printed_Achievable
import Definitions.hex_25.hex_85.Def_Printed_HandOver
import Definitions.hex_1b.hex_54.Def_Eight_ViaGrouping_Count
import Mathlib.Tactic
import Definitions.hex_62.hex_bc.Def_Printed_Count
import Theorems.hex_9f.hex_eb.Thm_Printed_formula_isNetwork
import Theorems.hex_d6.hex_cd.Thm_Printed_size_under
import Theorems.hex_9c.hex_2a.Thm_Eight_ViaGrouping_satNet_isNetworkP
import Theorems.hex_33.hex_b3.Thm_Groundwork_Prog_Evaluator_Correct_mono
import Theorems.hex_3f.hex_fb.Thm_Groundwork_Prog_PNet_Presents_mono
import Theorems.hex_24.hex_b0.Thm_Groundwork_Stepped_Reaches_mono
import Theorems.hex_5c.hex_d1.Thm_Groundwork_Stepped_Runs_mono
import Theorems.hex_b3.hex_da.Thm_Groundwork_TM_Frag_Within_mono
import Theorems.hex_12.hex_0b.Thm_Groundwork_TM_Run_trans
import Theorems.hex_4a.hex_62.Thm_Paper_Achievable_mono
import Theorems.hex_47.hex_12.Thm_Printed_AchievedBy_mono
import Theorems.hex_86.hex_ab.Thm_QueryMachines_QueryMachine_Reaches_mono
import Theorems.hex_98.hex_b7.Thm_QueryMachines_QueryMachine_Runs_mono
import Theorems.hex_67.hex_cb.Thm_QueryMachines_QueryMachine_WithinFrom_mono
import Theorems.hex_73.hex_a2.Thm_QueryMachines_QueryMachine_Within_mono
import Theorems.hex_fd.hex_05.Thm_Sat3_DecidesTM_mono
import Theorems.hex_ec.hex_f1.Thm_Sat3_InRateTM_mono
import Theorems.hex_0f.hex_20.Thm_Sat3_InTimeTM_mono


set_option autoImplicit false
section
section
open Printed
open Finset Groundwork Groundwork.Prog Groundwork.Prog.Count Eight Eight.SecNetworks Eight.ViaGrouping Paper QueryMachines
namespace Printed
theorem _root_.solution (hOn : StOnProcedures) {NM : NetMachine} {C₁ g K : ℕ} {e : ℝ} (hg : 0 < g) (k : ℕ) (h : ComputesNetworks NM C₁ g K e) :
    ∃ C : ℕ, ∀ Φ : Fml, ∃ T : ℕ,
      (networkOnSteps g NM (formulaProcs g k)).Runs Φ T (size Φ + 2 * g + 6 * (mu g Φ * k) + 10 + C * (size Φ + satPf g k Φ + 1) ^ C) (wordNet g k Φ).value ∧
      (T : ℝ) ≤ C * (2 : ℝ) ^ (e * ((wordNet g k Φ).U : ℝ) + (e + 2) * ((g : ℝ) * (satPf g k Φ : ℝ)) / K) * ((satPf g k Φ : ℝ) + 1) ^ C := by
  refine ⟨3 * C₁ + 5, fun Φ => ?_⟩
  obtain ⟨_, hv, hU⟩ := satNet_isNetworkP hg k Φ
  obtain ⟨T, hrun, hT⟩ := hOn NM C₁ g K e h Fml (formulaProcs g k) Φ (satNet g k Φ) _ _ _ _ (formula_isNetwork hg k Φ)
  rw [hv] at hrun
  rw [hU, Nat.cast_one, mul_one] at hT
  refine ⟨T, hrun.mono le_rfl ?_, hT.trans ?_⟩
  · have := size_under (size Φ) (satPf g k Φ) C₁
    omega
  · have he : e * ((wordNet g k Φ).U : ℝ) + (e + 2) * ((g : ℝ) * (satPf g k Φ : ℝ)) / K = e * (((wordNet g k Φ).U : ℝ) + (g : ℝ) * (satPf g k Φ : ℝ) / K) + 2 * ((g : ℝ) * (satPf g k Φ : ℝ)) / K := by ring
    rw [he]
    have hY : (1 : ℝ) ≤ (satPf g k Φ : ℝ) + 1 := by linarith [(Nat.cast_nonneg (satPf g k Φ) : (0 : ℝ) ≤ _)]
    have h2 : ((satPf g k Φ : ℝ) + 1) ^ C₁ ≤ ((satPf g k Φ : ℝ) + 1) ^ (3 * C₁ + 5) := pow_le_pow_right₀ hY (by omega)
    have h3 : 3 * (C₁ : ℝ) ≤ ((3 * C₁ + 5 : ℕ) : ℝ) := by push_cast; linarith
    calc 3 * ((C₁ : ℝ) * (2 : ℝ) ^ (e * (((wordNet g k Φ).U : ℝ) + (g : ℝ) * (satPf g k Φ : ℝ) / K) + 2 * ((g : ℝ) * (satPf g k Φ : ℝ)) / K) * ((satPf g k Φ : ℝ) + 1) ^ C₁)
        = 3 * (C₁ : ℝ) * (2 : ℝ) ^ (e * (((wordNet g k Φ).U : ℝ) + (g : ℝ) * (satPf g k Φ : ℝ) / K) + 2 * ((g : ℝ) * (satPf g k Φ : ℝ)) / K) * ((satPf g k Φ : ℝ) + 1) ^ C₁ := by ring
      _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_right h3 (by positivity)) h2 (by positivity) (by positivity)
end Printed
