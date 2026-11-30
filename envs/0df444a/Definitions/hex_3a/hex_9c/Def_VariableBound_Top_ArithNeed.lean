-- Prove2me | Definitions.hex_3a.hex_9c.Def_VariableBound_Top_ArithNeed
-- name    : VariableBound_Top_ArithNeed
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-04T23:29:42.659334+00:00
-- url     : https://prove2.me/theorems/3a9c0434-90be-4808-8900-64c08dee6584
-- title:
--   Arith Need
-- statement:
--   Definitions and structural lemmas for Arith Need, from Anthropic’s pinned ETH development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/variables/VariableBound/Top/ArithNeed.lean

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_50.hex_a3.Def_VariableBound_Top_ArithDefs
import Definitions.hex_f3.hex_4c.Def_ClauseBound_ParityChecks_ArithOL
import Definitions.hex_f3.hex_4c.Def_ClauseBound_ParityChecks_ArithOL
import Definitions.hex_74.hex_f1.Def_ClauseBound_TopN_Arith
import Definitions.hex_74.hex_f1.Def_ClauseBound_TopN_Arith
import Definitions.hex_85.hex_b4.Def_ClauseBound_Alg_TopArith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Theorems.hex_cc.hex_2e.Thm_Groundwork_PolyT_all
attribute [local fun_prop] Groundwork.PolyT.all


set_option autoImplicit false
section
section
@[expose] section
namespace VariableBound.ArithNeed
open Groundwork PaddedDescent PaddedDescent.F CountKSatRate ClauseBound.Alg ClauseBound.Alg.TopArith ClauseBound.TopN ClauseBound.TopN.Arith ClauseBound.ParityChecks ClauseBound.ParityChecks.ArithOL UniformInK VariableBound.Net
end VariableBound.ArithNeed
namespace VariableBound
end VariableBound


