-- Prove2me | Definitions.hex_0c.hex_5c.Def_VariableBound_Net_SizeU
-- name    : VariableBound_Net_SizeU
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-04T23:07:40.377263+00:00
-- url     : https://prove2.me/theorems/0c5c6157-f200-4e01-9c79-f07f4baaa649
-- title:
--   Size U
-- statement:
--   Definitions and structural lemmas for Size U, from Anthropic’s pinned ETH development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/variables/VariableBound/Net/SizeU.lean

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_84.hex_64.Def_VariableBound_Net_Defs
import Definitions.hex_6b.hex_9f.Def_VariableBound_Net_Tests
import Definitions.hex_30.hex_2f.Def_VariableBound_Params_Ineq
import Definitions.hex_e9.hex_31.Def_ClauseBound_ParityChecks_Binom
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
set_option autoImplicit false
section
section
@[expose] section
namespace VariableBound.Net.SizeU
open Finset Groundwork AppVariables
variable {k g n nb M : ℕ} {D : Dat} {fl : Bool} {y : ℕ}
end VariableBound.Net.SizeU


