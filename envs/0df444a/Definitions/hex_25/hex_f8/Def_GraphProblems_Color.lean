-- Prove2me | Definitions.hex_25.hex_f8.Def_GraphProblems_Color
-- name    : GraphProblems_Color
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-04T17:56:09.465916+00:00
-- url     : https://prove2.me/theorems/25f8fb2d-a12f-4b68-b170-c9424e264b38
-- title:
--   Color
-- statement:
--   Definitions and structural lemmas for Color, from Anthropic’s pinned ETH development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/consequences/GraphProblems/Color.lean

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_e9.hex_11.Def_GraphProblems_Blocks
set_option autoImplicit false
section
section
@[expose] section
namespace GraphProblems
open Groundwork Groundwork.Prog CountKSat Finset
namespace Color
open Blocks
def asg {n k : ℕ} (col : Fin n → Fin k) (x : Fin (n * k)) : Bool :=
  decide ((col ⟨x.val / k, Nat.div_lt_of_lt_mul (lt_of_lt_of_eq x.2 (mul_comm n k))⟩).val = x.val % k)
end Color
end GraphProblems


