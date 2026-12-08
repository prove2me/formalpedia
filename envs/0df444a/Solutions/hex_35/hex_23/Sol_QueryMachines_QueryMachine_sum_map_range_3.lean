-- Prove2me | solution 3 for QueryMachines.QueryMachine.sum_map_range
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T13:35:22.321502+00:00
-- url     : https://prove2.me/submissions/263ec4c1-a207-4550-9467-e751f33d6212

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_4b.hex_5d.Def_QueryMachines_CombRunsStatement
import Definitions.hex_e3.hex_fd.Def_QueryMachines_Runs
import Mathlib.Tactic
import Definitions.hex_2f.hex_4a.Def_QueryMachines_CombRuns
import Theorems.hex_b7.hex_d3.Thm_Groundwork_PolyT_map
import Theorems.hex_fa.hex_16.Thm_Groundwork_PolyT_sum
import Theorems.hex_28.hex_75.Thm_Groundwork_Stepped_sum_map_range
attribute [local fun_prop] Groundwork.PolyT.map
attribute [local fun_prop] Groundwork.PolyT.sum


set_option autoImplicit false
section
section
open QueryMachines QueryMachines.QueryMachine
open Groundwork Finset
variable {Q Q' A α α₁ α₂ β γ τ : Type}
theorem solution (f : ℕ → ℕ) (n : ℕ) : ((List.range n).map f).sum = ∑ y ∈ range n, f y := by
  try intros
  first
  | rfl
  | omega
  | ring
  | norm_num
  | decide
  | simp
  | simp_all
  | (norm_cast; first | omega | ring | simp_all)
  | (simp_all; first | omega | ring | norm_num)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold List.range; try unfold map; try unfold sum; first | rfl | omega | ring | norm_num | simp_all | grind)
