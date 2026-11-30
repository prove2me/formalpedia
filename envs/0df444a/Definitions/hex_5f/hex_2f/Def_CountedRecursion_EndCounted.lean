-- Prove2me | Definitions.hex_5f.hex_2f.Def_CountedRecursion_EndCounted
-- name    : CountedRecursion_EndCounted
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-05T06:14:52.3002+00:00
-- url     : https://prove2.me/theorems/5f2f3728-11eb-4bde-b728-5a99a74444c7
-- title:
--   End Counted
-- statement:
--   Definitions and structural lemmas for End Counted, from Anthropic’s pinned ETH development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/rates/CountedRecursion/EndCounted.lean

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_db.hex_e2.Def_CountedRecursion_EndBounds
import Definitions.hex_76.hex_1e.Def_CountedRecursion_CliqueReads
import Mathlib.Tactic
set_option autoImplicit false
section
section
@[expose] section
namespace ExplicitCost
open Finset Groundwork Groundwork.Prog Groundwork.Prog.NetE Groundwork.Grid PaddedDescent.F ClauseBound.Alg ClauseBound.Alg.GridNet Eight Eight.SecNetworks Eight.Level Eight.ViaGrouping Paper QueryMachines Printed
end ExplicitCost


