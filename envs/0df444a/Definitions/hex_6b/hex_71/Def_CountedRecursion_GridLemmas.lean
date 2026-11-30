-- Prove2me | Definitions.hex_6b.hex_71.Def_CountedRecursion_GridLemmas
-- name    : CountedRecursion_GridLemmas
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-05T06:06:14.259348+00:00
-- url     : https://prove2.me/theorems/6b71512a-4f31-4140-a673-166627018458
-- title:
--   Grid Lemmas
-- statement:
--   Definitions and structural lemmas for Grid Lemmas, from Anthropic’s pinned ETH development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/rates/CountedRecursion/GridLemmas.lean

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_58.hex_d7.Def_CountedRecursion_SquareGrid
import Mathlib.Tactic
import Theorems.hex_9e.hex_e8.Thm_Groundwork_PolyT_congr

set_option autoImplicit false
section
section
@[expose] section
namespace ExplicitCost
open Finset Groundwork Groundwork.Prog Groundwork.Prog.NetE Groundwork.Grid PaddedDescent.F ClauseBound.Alg ClauseBound.Alg.GridNet Eight Eight.SecNetworks Eight.Level Eight.ViaGrouping Paper QueryMachines Printed
section congr
variable {P P' : PiecesF} {h ℓ : ℕ}
end congr
end ExplicitCost


