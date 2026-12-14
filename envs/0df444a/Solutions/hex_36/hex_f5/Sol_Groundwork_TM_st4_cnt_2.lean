-- Prove2me | solution 2 for Groundwork.TM.st4_cnt
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T03:22:24.545334+00:00
-- url     : https://prove2.me/submissions/f9ed041f-7adb-4493-9411-510d63f13166

import Mathlib
/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_03.hex_13.Def_ToTuring_TM_Rename
import Definitions.hex_f7.hex_58.Def_ToTuring_TM_Stacks
import Definitions.hex_a3.hex_ef.Def_ToTuring_TM_Move
set_option autoImplicit false
section
section
open Groundwork Groundwork.TM
open Turing
variable (A B₁ B₂ C W : List Sym)
theorem solution : st4 A B₁ B₂ C .cnt = C := by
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
  | (try unfold st4; try unfold cnt; first | rfl | ring | abel | norm_num | simp_all | grind)
