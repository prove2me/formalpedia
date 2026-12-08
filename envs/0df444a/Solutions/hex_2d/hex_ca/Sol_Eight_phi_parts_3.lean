-- Prove2me | solution 3 for Eight.phi_parts
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T14:57:58.394465+00:00
-- url     : https://prove2.me/submissions/f9d4af38-df33-4cbf-8de5-c042163ba8cb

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
theorem solution (p q : Block) : phi p q = phiQ p q + phi1 p q + phi2 p q + phi3 p q := by
  try intros
  first
  | rfl
  | ring
  | abel
  | norm_num
  | simp
  | simp_all
  | (simp_all; first | ring | abel | norm_num)
  | (field_simp; first | ring | simp_all)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold phi; try unfold phiQ; try unfold phi1; first | rfl | ring | abel | norm_num | simp_all | grind)
