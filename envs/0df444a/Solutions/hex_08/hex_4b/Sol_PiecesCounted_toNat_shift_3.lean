-- Prove2me | solution 3 for PiecesCounted.toNat_shift
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T10:18:42.914844+00:00
-- url     : https://prove2.me/submissions/806d72e1-30ac-4ae2-a0da-b08499a550ba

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
  | (try unfold toNat; first | rfl | omega | ring | norm_num | simp_all | grind)
