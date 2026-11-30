-- Prove2me | Definitions.hex_75.hex_81.Def_Suffices_Main
-- name    : Suffices_Main
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-05T05:29:58.106466+00:00
-- url     : https://prove2.me/theorems/758175a8-9336-4239-a5f0-a03896ce178d
-- title:
--   Main
-- statement:
--   Definitions and structural lemmas for Main, from Anthropic’s pinned ETH development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/threesat/Suffices/Main.lean

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_b4.hex_9f.Def_Suffices_Loop
import Definitions.hex_d9.hex_76.Def_Suffices_Total
import Definitions.hex_27.hex_15.Def_Exits_Poly
import Definitions.hex_58.hex_79.Def_CountKSat_InOut
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
set_option autoImplicit false
section
section
@[expose] section
namespace Suffices
open Groundwork Groundwork.Prog Groundwork.Stepped CountKSat Paper SparsificationLemma Enumerate Exits
end Suffices


