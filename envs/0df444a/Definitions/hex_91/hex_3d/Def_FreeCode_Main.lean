-- Prove2me | Definitions.hex_91.hex_3d.Def_FreeCode_Main
-- name    : FreeCode_Main
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-05T09:08:38.3234+00:00
-- url     : https://prove2.me/theorems/913d432d-d976-4ecc-86f9-6a6a0c50c3e3
-- title:
--   Main
-- statement:
--   Definitions and structural lemmas for Main, from Anthropic’s pinned ETH development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/consequences/FreeCode/Main.lean

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_b4.hex_45.Def_KSatFreeCodeStatement
import Definitions.hex_3f.hex_81.Def_FreeCode_Defs
import Definitions.hex_26.hex_0e.Def_FreeCode_Reader
import Definitions.hex_30.hex_68.Def_FreeCode_Order
import Definitions.hex_e0.hex_59.Def_FreeCode_Random
import Definitions.hex_d8.hex_93.Def_FreeCode_Behind
import Definitions.hex_ed.hex_8d.Def_FreeCode_Brute
import Definitions.hex_e2.hex_30.Def_FreeCode_Tied
import Definitions.hex_b3.hex_32.Def_ToTuring_Machine_EndTM
import Mathlib.Tactic
set_option autoImplicit false
section
section
@[expose] section
namespace SatFree
open Groundwork FreeCode
open scoped NNReal ENNReal
end SatFree
namespace FreeCode
open SatFree
open scoped NNReal ENNReal
end FreeCode
namespace SatFree
open Groundwork FreeCode
open scoped NNReal ENNReal
end SatFree


