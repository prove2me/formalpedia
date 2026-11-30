-- Prove2me | Definitions.hex_e6.hex_07.Def_Consequences_Dom
-- name    : Consequences_Dom
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-05T09:11:41.708279+00:00
-- url     : https://prove2.me/theorems/e607045c-d884-405a-aa30-8969076bfbae
-- title:
--   Dom
-- statement:
--   Definitions and structural lemmas for Dom, from Anthropic’s pinned ETH development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/consequences/Consequences/Dom.lean

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_24.hex_0f.Def_Consequences_Defs
import Definitions.hex_89.hex_21.Def_Consequences_Sets
import Definitions.hex_f8.hex_c5.Def_SplitCount_Sizes
import Definitions.hex_f4.hex_16.Def_GraphProblems_Read
import Definitions.hex_e7.hex_49.Def_GraphProblems_Sets
import Definitions.hex_bf.hex_07.Def_GraphProblems_Cert
import Definitions.hex_98.hex_ea.Def_GraphProblems_DomTree
import Definitions.hex_88.hex_ef.Def_CountKSat_Walk
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
set_option autoImplicit false
section
section
@[expose] section
namespace Consequences
open Groundwork Groundwork.Prog Groundwork.Stepped Groundwork.Sparsify CountKSat GraphProblems Paper SplitCount
end Consequences


