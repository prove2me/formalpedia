-- Prove2me | solution 3 for CircuitLowerBound.Blocks.prevW_succ
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T13:23:50.245854+00:00
-- url     : https://prove2.me/submissions/a47ff224-794d-4aa4-8bed-f6ff59bd0882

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
  | (try unfold prevW; try unfold off; try unfold init; first | rfl | omega | ring | norm_num | simp_all | grind)
