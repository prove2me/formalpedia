-- Prove2me | solution 2 for Groundwork.Stepped.sum_map_range
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:31:35.543169+00:00
-- url     : https://prove2.me/submissions/c5b1ca58-1fd5-40ba-9c57-81f3273f780a

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_8d.hex_f5.Def_StepMachines_Prog_Stepped
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.List.Range
import Definitions.hex_70.hex_b4.Def_StepMachines_Prog_Range
set_option autoImplicit false
section
open Groundwork Groundwork.Stepped
open Finset
variable {α β γ : Type}
theorem solution (f : ℕ → ℕ) (n : ℕ) : ((List.range n).map f).sum = ∑ y ∈ range n, f y := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
