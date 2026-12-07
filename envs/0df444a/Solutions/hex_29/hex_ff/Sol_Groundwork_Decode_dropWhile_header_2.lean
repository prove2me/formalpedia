-- Prove2me | solution 2 for Groundwork.Decode.dropWhile_header
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:50:11.089877+00:00
-- url     : https://prove2.me/submissions/f9099c6c-e43b-4030-92f8-0ad89b266b81

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_ea.hex_61.Def_ThreeSatStatement
import Definitions.hex_c5.hex_aa.Def_StepMachines_Prog_Chunks
import Mathlib.Data.Nat.Size
import Definitions.hex_bb.hex_ad.Def_StepMachines_Math_Formula
import Definitions.hex_d4.hex_ec.Def_StepMachines_Prog_Decode
set_option autoImplicit false
section
open Groundwork Groundwork.Decode
open Sat3
theorem solution (n : ℕ) (l : List Bool) :
    (List.replicate n true ++ false :: l).dropWhile id = false :: l := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
