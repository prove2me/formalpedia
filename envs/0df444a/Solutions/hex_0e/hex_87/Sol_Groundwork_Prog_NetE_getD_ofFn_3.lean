-- Prove2me | solution 3 for Groundwork.Prog.NetE.getD_ofFn
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T13:33:28.991287+00:00
-- url     : https://prove2.me/submissions/325ab696-ba05-43e0-af16-4000c26873db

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
  | (try unfold List.ofFn; try unfold getD; try unfold G.val; first | rfl | omega | ring | norm_num | simp_all | grind)
