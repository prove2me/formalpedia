-- Prove2me | Definitions.hex_57.hex_06.Def_ClauseBound_TopN_Gen
-- name    : ClauseBound_TopN_Gen
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-04T23:00:51.003386+00:00
-- url     : https://prove2.me/theorems/5706e3b1-22b3-493d-a1a8-0f884b6473f6
-- title:
--   Gen
-- statement:
--   Definitions and structural lemmas for Gen, from Anthropic’s pinned ETH development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/rates/ClauseBound/TopN/Gen.lean

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_70.hex_6d.Def_ClauseBound_TopN_Defs
import Definitions.hex_7c.hex_0d.Def_ClauseBound_Gen_Defs
import Definitions.hex_e5.hex_9c.Def_ClauseBound_Gen_End
import Definitions.hex_74.hex_f1.Def_ClauseBound_TopN_Arith
import Definitions.hex_74.hex_f1.Def_ClauseBound_TopN_Arith
import Theorems.hex_cc.hex_2e.Thm_Groundwork_PolyT_all
attribute [local fun_prop] Groundwork.PolyT.all


set_option autoImplicit false
section
section
namespace ClauseBound.TopN
open Groundwork PaddedDescent.F ClauseBound.Alg ClauseBound.Gen Levels.Gen
end ClauseBound.TopN
end
namespace ClauseBound.TopN.GenN
open Groundwork PaddedDescent.F ClauseBound.Alg ClauseBound.Gen ClauseBound.Gen.End Levels.Gen ClauseBound.TopN.Arith
end ClauseBound.TopN.GenN
namespace ClauseBound.TopN
open Groundwork PaddedDescent.F ClauseBound.Alg ClauseBound.Gen ClauseBound.Gen.End Levels.Gen ClauseBound.TopN.Arith ClauseBound.TopN.GenN
end ClauseBound.TopN


