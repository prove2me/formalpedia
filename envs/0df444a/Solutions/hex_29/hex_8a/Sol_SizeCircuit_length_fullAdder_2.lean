-- Prove2me | solution 2 for SizeCircuit.length_fullAdder
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T16:55:04.137487+00:00
-- url     : https://prove2.me/submissions/2c38c4b9-48bc-4c1f-8d1c-651a61536197

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_40.hex_dd.Def_SizeCircuit_CircuitDefs
import Mathlib.Tactic
import Definitions.hex_72.hex_ee.Def_SizeCircuit_Addition
import Theorems.hex_77.hex_da.Thm_Groundwork_PolyT_length
attribute [local fun_prop] Groundwork.PolyT.length


set_option autoImplicit false
section
section
open SizeCircuit
open Groundwork CircuitLowerBound CircuitLowerBound.Blocks
theorem solution (N a u w : ℕ) : (fullAdder N a u w).length = 5 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
