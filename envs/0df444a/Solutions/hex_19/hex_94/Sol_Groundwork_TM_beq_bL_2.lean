-- Prove2me | solution 2 for Groundwork.TM.beq_bL
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T03:22:22.177421+00:00
-- url     : https://prove2.me/submissions/6e972372-0337-4fdc-826b-ceab4d28e248

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Mathlib.Data.List.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic.Ring
import Definitions.hex_4c.hex_42.Def_ToTuring_TM_Tree
set_option autoImplicit false
section
section
open Groundwork Groundwork.TM
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem solution (b : Bool) : (Sym.bit b == Sym.L) = false := by
  try intros
  first
  | rfl
  | decide
  | norm_num
  | omega
  | (intro j; first | decide | rfl)
  | (simp; first | rfl | decide | norm_num | omega)
  | grind
  | aesop
