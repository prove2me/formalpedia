-- Prove2me | solution 3 for Groundwork.wd_bool
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T13:32:41.788683+00:00
-- url     : https://prove2.me/submissions/e91a1e5c-498c-4732-a495-c6c174fd3482

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_16.hex_26.Def_ToTuring_Enc
import Definitions.hex_78.hex_27.Def_ToTuring_EncLemmas
set_option autoImplicit false
section
section
open Groundwork
open TM Enc
variable {α β : Type} [Enc α] [Enc β]
theorem solution (b : Bool) : wd b = [.bit b] := by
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
  | (try unfold bit; first | rfl | ring | abel | norm_num | simp_all | grind)
