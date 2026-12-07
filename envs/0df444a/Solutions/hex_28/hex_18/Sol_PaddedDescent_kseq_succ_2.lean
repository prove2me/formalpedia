-- Prove2me | solution 2 for PaddedDescent.kseq_succ
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:16:45.509486+00:00
-- url     : https://prove2.me/submissions/2a0bd5b8-969d-4d6c-ba04-7e10f2fb51eb

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Mathlib.Algebra.Order.Ring.Nat
import Definitions.hex_00.hex_19.Def_PaddedDescent_Params
set_option autoImplicit false
section
section
open PaddedDescent
attribute [local semireducible] kseq
theorem solution (j : ℕ) : kseq (j + 1) = 2 * (kseq j + 47 + j) := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
