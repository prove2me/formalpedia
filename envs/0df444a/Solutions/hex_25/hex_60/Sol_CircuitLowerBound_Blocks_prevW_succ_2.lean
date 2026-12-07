-- Prove2me | solution 2 for CircuitLowerBound.Blocks.prevW_succ
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:19:16.029586+00:00
-- url     : https://prove2.me/submissions/95abc47b-9ec3-4172-b017-791205f2ba91

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_bb.hex_c5.Def_CircuitLowerBound_InterfacesPolyT
import Mathlib.Tactic
import Definitions.hex_54.hex_f4.Def_CircuitLowerBound_Circ_Blocks
set_option autoImplicit false
section
section
open CircuitLowerBound CircuitLowerBound.Blocks
open ENP Groundwork
theorem solution (off init i : ℕ) : prevW off init (i + 1) = off + i := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
