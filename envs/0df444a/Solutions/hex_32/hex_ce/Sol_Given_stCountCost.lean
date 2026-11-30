-- Prove2me | solution 1 for Given.stCountCost
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-05T12:01:47.156197+00:00
-- url     : https://prove2.me/submissions/a1a450d1-6909-4893-9d41-68e76e203972

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_b1.hex_37.Def_Given_Level
import Mathlib.Tactic
import Definitions.hex_43.hex_1a.Def_Given_End
import Theorems.hex_c8.hex_55.Thm_Given_stClique
import Theorems.hex_2e.hex_44.Thm_Given_onFormula
import Theorems.hex_4f.hex_1b.Thm_Eight_ViaGrouping_Correct_onFormula
import Theorems.hex_12.hex_fb.Thm_Exits_stClique
import Theorems.hex_33.hex_b3.Thm_Groundwork_Prog_Evaluator_Correct_mono
import Theorems.hex_3f.hex_fb.Thm_Groundwork_Prog_PNet_Presents_mono
import Theorems.hex_24.hex_b0.Thm_Groundwork_Stepped_Reaches_mono
import Theorems.hex_5c.hex_d1.Thm_Groundwork_Stepped_Runs_mono
import Theorems.hex_b3.hex_da.Thm_Groundwork_TM_Frag_Within_mono
import Theorems.hex_12.hex_0b.Thm_Groundwork_TM_Run_trans
import Theorems.hex_32.hex_63.Thm_P2M_ClauseBound_ParityChecks_Params_Big_hA__29d1a60c342c
import Theorems.hex_4a.hex_62.Thm_Paper_Achievable_mono
import Theorems.hex_5d.hex_a1.Thm_Paper_levelK_ge
import Theorems.hex_47.hex_12.Thm_Printed_AchievedBy_mono
import Theorems.hex_63.hex_db.Thm_Printed_cost_of_bound
import Theorems.hex_b4.hex_47.Thm_Printed_cost_with_first_line
import Theorems.hex_d0.hex_c8.Thm_Printed_firstLine_poly
import Theorems.hex_11.hex_3a.Thm_Printed_onFormula
import Theorems.hex_e3.hex_42.Thm_Printed_stClique
import Theorems.hex_83.hex_6b.Thm_Printed_stGroupingPoly
import Theorems.hex_f4.hex_fc.Thm_Printed_stGroupingTied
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
open Given
open Finset Groundwork Groundwork.Prog Groundwork.Prog.Count Eight Eight.SecNetworks Eight.ViaGrouping Paper QueryMachines Printed
namespace Given
theorem _root_.solution : StCountCost := by
  intro δ' ℓ hδ' h1 hK hE
  obtain ⟨hp, Cc, hA⟩ := stClique ℓ
  have hK2 : 2 ≤ levelK ℓ := (by norm_num : 2 ≤ 64).trans (levelK_ge ℓ)
  obtain ⟨C₁, hC₁⟩ := stGroupingTied (levelK ℓ) (δ' / 12) (CLIQUE ℓ) Cc hK2 (by positivity) (hA.mono hE)
  have hC₁' : ComputesNetworks (NETWORK ℓ) C₁ (levelG ℓ) (levelK ℓ) (δ' / 12) := hC₁
  have hg : 0 < levelG ℓ := Nat.mul_pos (by norm_num) (pow_pos (by omega) 8)
  obtain ⟨hpoly, hbound⟩ := onFormula hg 3 hC₁'
  obtain ⟨A, hA'⟩ := cost_of_bound hδ' h1 hg hK hbound
  exact ⟨firstLine_poly (hpoly (stGroupingPoly _ _ _ hp)), A + 4, cost_with_first_line hA'⟩
end Given
