-- Prove2me | solution 2 for Eight.bxor_bit2
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:18:35.589644+00:00
-- url     : https://prove2.me/submissions/152b8a4f-0919-496f-ab09-5eda5f4b1299

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_f6.hex_52.Def_EightSquareStatement
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Definitions.hex_7c.hex_66.Def_Eight_SecCrossing_Identity
set_option autoImplicit false
section
section
open Eight
open Finset
theorem solution (p q : Block) : (bxor p q).2.1 = (p.2.1 ^^ q.2.1) := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
