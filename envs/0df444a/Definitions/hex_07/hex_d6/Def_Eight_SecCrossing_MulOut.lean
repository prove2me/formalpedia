-- Prove2me | Definitions.hex_07.hex_d6.Def_Eight_SecCrossing_MulOut
-- name    : Eight_SecCrossing_MulOut
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-04T22:09:52.868509+00:00
-- url     : https://prove2.me/theorems/07d66f5b-7461-4a4f-8adf-ce1c61dff42d
-- title:
--   Sec Crossing Mul Out
-- statement:
--   Definitions and structural lemmas for Sec Crossing Mul Out, from Anthropic’s pinned ETH development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/networks/Eight/SecCrossing_MulOut.lean

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_e1.hex_af.Def_Eight_SecCrossing_PolyDefs
import Definitions.hex_62.hex_e1.Def_Eight_SecCrossing_Blocks
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Nat.Size
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
set_option autoImplicit false
section
section
@[expose] section
namespace Eight
open Groundwork PaddedDescent.F Finset Polynomial
end Eight


