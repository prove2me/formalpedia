-- Prove2me | Definitions.hex_9f.hex_4f.Def_FreeCode_Code
-- name    : FreeCode_Code
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-05T08:32:06.882455+00:00
-- url     : https://prove2.me/theorems/9f4f42fd-4014-4b12-9d6c-c50b42177120
-- title:
--   Code
-- statement:
--   Definitions and structural lemmas for Code, from Anthropic’s pinned ETH development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/consequences/FreeCode/Code.lean

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_3f.hex_81.Def_FreeCode_Defs
import Definitions.hex_12.hex_fd.Def_WidthK_Decode
import Mathlib.Tactic
set_option autoImplicit false
section
section
@[expose] section
namespace FreeCode
open Groundwork Groundwork.Prog Groundwork.Decode
open Sat3 (Lit CNF slot)
end FreeCode


