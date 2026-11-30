-- Prove2me | Definitions.hex_8e.hex_7e.Def_FromPrinted_Core
-- name    : FromPrinted_Core
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-05T08:56:07.167305+00:00
-- url     : https://prove2.me/theorems/8e7e9f88-50fe-4809-971c-089a0744d914
-- title:
--   Core
-- statement:
--   Definitions and structural lemmas for Core, from Anthropic’s pinned ETH development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/consequences/FromPrinted/Core.lean

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_2c.hex_67.Def_FromPrinted_SatDefs
import Definitions.hex_bb.hex_4e.Def_Printed_End
import Definitions.hex_62.hex_bc.Def_Printed_Count
import Definitions.hex_0d.hex_c8.Def_SplitSat_Leaf
import Definitions.hex_2f.hex_44.Def_GraphProblems_Engine
import Definitions.hex_b7.hex_1c.Def_Enumerate_Enumeration
import Definitions.hex_27.hex_15.Def_Exits_Poly
import Definitions.hex_58.hex_79.Def_CountKSat_InOut
import Definitions.hex_54.hex_c1.Def_CountKSat_Poly
import Definitions.hex_a2.hex_58.Def_WidthK_Top_Poly
import Mathlib.Tactic
set_option autoImplicit false
section
section
@[expose] section
section
open Groundwork Groundwork.Prog Groundwork.Stepped Groundwork.Sparsify WidthK.Prog UniformInK Paper CountKSat Eight Eight.ViaGrouping GraphProblems SplitSat
namespace FromPrinted.SplitSat
end FromPrinted.SplitSat
end


