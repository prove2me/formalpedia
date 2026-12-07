-- Prove2me | solution 2 for Groundwork.Prog.NetE.getD_ofFn
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:33:51.287062+00:00
-- url     : https://prove2.me/submissions/cfb84290-7d82-4fd1-bfc2-b78a34239eb6

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_7d.hex_cf.Def_StepMachines_Prog_NetProg
import Definitions.hex_fa.hex_d4.Def_StepMachines_Prog_NetVal
set_option autoImplicit false
section
open Groundwork
open Finset
open Groundwork.Prog Groundwork.Prog.NetE
variable {C : Type} {K g : ℕ} (Np : PNet C)
theorem solution (θ : Fin K → List Bool) (G : Fin K) : (List.ofFn θ).getD G.val [] = θ G := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
