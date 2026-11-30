-- Prove2me | solution 1 for Exits.stFirstUntil
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-05T07:39:07.408304+00:00
-- url     : https://prove2.me/submissions/81014c8a-7b15-43a1-89d7-5482e0443167

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_7a.hex_2b.Def_Exits_Tested
import Definitions.hex_70.hex_b4.Def_StepMachines_Prog_Range
import Definitions.hex_70.hex_b4.Def_StepMachines_Prog_Range
import Definitions.hex_64.hex_17.Def_StepMachines_Prog_Walk
import Definitions.hex_64.hex_17.Def_StepMachines_Prog_Walk
import Definitions.hex_3d.hex_6b.Def_Exits_Runs
import Theorems.hex_e8.hex_f6.Thm_Exits_stFoldUntil
import Theorems.hex_1a.hex_39.Thm_Exits_stFirstUntilOf

set_option autoImplicit false
section
section
open Exits
open Finset Groundwork Groundwork.Stepped
open Groundwork.Sparsify (leaves)
variable {α β γ τ ν : Type}
namespace Exits
theorem _root_.solution : StFirstUntil := stFirstUntilOf stFoldUntil
end Exits
