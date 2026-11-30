-- Prove2me | Definitions.hex_98.hex_e9.Def_Sat3Graph_Ask
-- name    : Sat3Graph_Ask
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-05T08:48:29.402524+00:00
-- url     : https://prove2.me/theorems/98e90925-8e3b-4c67-b003-6bc387f4bd56
-- title:
--   Ask
-- statement:
--   Definitions and structural lemmas for Ask, from Anthropic’s pinned ETH development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/consequences/Sat3Graph/Ask.lean

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_be.hex_0c.Def_Sat3Graph_Defs
import Definitions.hex_45.hex_17.Def_Sat3Graph_Split
import Definitions.hex_0d.hex_c8.Def_SplitSat_Leaf
import Definitions.hex_49.hex_a2.Def_SizeCircuit_Gamma
import Definitions.hex_26.hex_c7.Def_SizeCircuit_Sized
import Mathlib.Tactic
set_option autoImplicit false
section
section
@[expose] section
namespace Sat3Graph
open Groundwork Groundwork.Prog CountKSat GraphProblems Paper Eight.Width SizeCircuit SplitSat
end Sat3Graph


