-- Prove2me | solution 2 for PiecesCounted.toNat_shift
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:14:50.527738+00:00
-- url     : https://prove2.me/submissions/36ac6dac-a546-4051-b6b7-a0f15439ed14

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_00.hex_98.Def_PiecesCountedStatement
import Mathlib.Tactic
import Definitions.hex_ee.hex_54.Def_PiecesCounted_PaddedData
set_option autoImplicit false
section
section
open PiecesCounted
open Finset Groundwork Groundwork.Prog ClauseBound.Alg
theorem solution (j : ℕ) (s : ℤ) : ((j : ℤ) + s - s).toNat = j := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
