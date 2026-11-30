-- Prove2me | Definitions.hex_ef.hex_a9.Def_ToTuring_Lib_Unary
-- name    : ToTuring_Lib_Unary
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-04T19:26:15.069505+00:00
-- url     : https://prove2.me/theorems/efa9cece-0915-4898-bac0-a9d396e1b9db
-- title:
--   Unary
-- statement:
--   Definitions and structural lemmas for Unary, from Anthropic’s pinned ETH development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/machines/ToTuring/Lib/Unary.lean

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_b1.hex_a5.Def_ToTuring_Lib_List2
import Definitions.hex_cf.hex_56.Def_ToTuring_Lib_Nat2
set_option autoImplicit false
section
section
namespace Groundwork.Unary
variable {α β γ δ ε : Type} [Enc α] [Enc β] [Enc γ] [Enc δ] [Enc ε]
variable {f g : α → ℕ}
end Groundwork.Unary


