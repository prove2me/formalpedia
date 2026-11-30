-- Prove2me | Definitions.hex_08.hex_69.Def_Coding_OccLinks
-- name    : Coding_OccLinks
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-04T23:01:28.881219+00:00
-- url     : https://prove2.me/theorems/086932fb-436a-46d0-b37d-4497009ef47f
-- title:
--   Occ Links
-- statement:
--   Definitions and structural lemmas for Occ Links, from Anthropic’s pinned ETH development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/networks/Coding/OccLinks.lean

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_42.hex_fa.Def_Coding_OccLists
import Definitions.hex_34.hex_94.Def_StepMachines_Prog_CountNet
import Definitions.hex_34.hex_94.Def_StepMachines_Prog_CountNet
import Mathlib.Tactic.Ring
import Theorems.hex_cc.hex_2e.Thm_Groundwork_PolyT_all
attribute [local fun_prop] Groundwork.PolyT.all


set_option autoImplicit false
section
section
@[expose] section
namespace Coding
open Groundwork Groundwork.Prog Groundwork.Prog.Count
variable {g : ℕ} {Φ : Fml}
end Coding


