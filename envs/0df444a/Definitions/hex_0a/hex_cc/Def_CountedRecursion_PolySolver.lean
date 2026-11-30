-- Prove2me | Definitions.hex_0a.hex_cc.Def_CountedRecursion_PolySolver
-- name    : CountedRecursion_PolySolver
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-05T08:40:18.590464+00:00
-- url     : https://prove2.me/theorems/0acc9d41-4200-4c42-a27a-243ba991a724
-- title:
--   Poly Solver
-- statement:
--   Definitions and structural lemmas for Poly Solver, from Anthropic’s pinned ETH development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/rates/CountedRecursion/PolySolver.lean

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_ed.hex_5d.Def_CountedRecursion_PolySolverData
import Definitions.hex_b2.hex_72.Def_CountedRecursion_PolyRules
import Definitions.hex_84.hex_80.Def_CountedRecursion_Numbers
import Definitions.hex_2b.hex_51.Def_ToTuring_Poly_Brute
import Mathlib.Tactic
set_option autoImplicit false
section
section
@[expose] section
namespace ExplicitCost
open Groundwork Groundwork.Prog Groundwork.Prog.NetE Groundwork.Grid PaddedDescent.F ClauseBound.Alg ClauseBound.Alg.CertGridG Eight Eight.SecNetworks QueryMachines Printed
end ExplicitCost


