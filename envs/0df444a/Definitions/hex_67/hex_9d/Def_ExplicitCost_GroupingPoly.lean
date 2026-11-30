-- Prove2me | Definitions.hex_67.hex_9d.Def_ExplicitCost_GroupingPoly
-- name    : ExplicitCost_GroupingPoly
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-05T08:32:09.38603+00:00
-- url     : https://prove2.me/theorems/679d0f5c-d6f5-49cd-9b0c-8ea0e4d84216
-- title:
--   Grouping Poly
-- statement:
--   Definitions and structural lemmas for Grouping Poly, from Anthropic’s pinned ETH development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/rates/ExplicitCost/GroupingPoly.lean

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_01.hex_c5.Def_ExplicitCost_GroupingDefs
import Definitions.hex_cf.hex_e5.Def_ExplicitCost_Poly
import Definitions.hex_27.hex_15.Def_Exits_Poly
import Definitions.hex_1a.hex_bb.Def_QueryMachines_Poly
import Definitions.hex_0c.hex_7b.Def_PaddedDescent_F_CertNet
import Mathlib.Tactic
set_option autoImplicit false
section
section
@[expose] section
namespace ExplicitCost
open Finset Groundwork Groundwork.Prog Groundwork.Prog.NetE Eight Eight.SecNetworks Eight.ViaGrouping Paper QueryMachines Printed PaddedDescent.F.CertNet
variable {α : Type} [Enc α]
end ExplicitCost


