-- Prove2me | solution 2 for Groundwork.DecodeK.enc_eq
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:56:17.172207+00:00
-- url     : https://prove2.me/submissions/f983e7cd-cdd9-4ed0-b8c8-ef90dcd60277

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_72.hex_33.Def_KSatStatement
import Definitions.hex_d4.hex_ec.Def_StepMachines_Prog_Decode
import Definitions.hex_d4.hex_ec.Def_StepMachines_Prog_Decode
import Definitions.hex_d4.hex_ec.Def_StepMachines_Prog_Decode
import Definitions.hex_bb.hex_ad.Def_StepMachines_Math_Formula
import Definitions.hex_bb.hex_ad.Def_StepMachines_Math_Formula
import Definitions.hex_12.hex_fd.Def_WidthK_Decode
import Theorems.hex_74.hex_b0.Thm_Groundwork_Decode_enc_eq

set_option autoImplicit false
section
open Groundwork Groundwork.DecodeK
open Sat3 (Lit CNF Satisfiable slot)
open SatK
open Groundwork.Decode
theorem solution (k : ℕ) {n : ℕ} (φ : CNF n) : enc k φ = List.replicate n true ++ false :: (φ.map (blk k n)).flatten := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
