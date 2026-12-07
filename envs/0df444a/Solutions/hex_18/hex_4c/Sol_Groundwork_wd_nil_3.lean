-- Prove2me | solution 3 for Groundwork.wd_nil
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:59:38.69635+00:00
-- url     : https://prove2.me/submissions/1463fdbf-b4f6-41c7-a218-45c4a15a5cd8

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
theorem solution : wd ([] : List α) = [.L, .R] := by 
  first | rfl | exact bot_le | exact le_top | exact le_rfl | simp
