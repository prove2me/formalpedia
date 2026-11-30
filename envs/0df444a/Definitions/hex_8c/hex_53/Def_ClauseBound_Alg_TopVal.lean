-- Prove2me | Definitions.hex_8c.hex_53.Def_ClauseBound_Alg_TopVal
-- name    : ClauseBound_Alg_TopVal
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-04T22:55:35.248023+00:00
-- url     : https://prove2.me/theorems/8c5370bd-b7eb-416c-bfdd-3d8692a82a32
-- title:
--   Top Val
-- statement:
--   Definitions and structural lemmas for Top Val, from Anthropic’s pinned ETH development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/rates/ClauseBound/Alg/TopVal.lean

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_3a.hex_bc.Def_ClauseBound_Alg_Top
import Definitions.hex_60.hex_bf.Def_PaddedDescent_F_RebalG
import Definitions.hex_24.hex_d8.Def_CountKSat_Value
import Definitions.hex_58.hex_79.Def_CountKSat_InOut
import Definitions.hex_fa.hex_d4.Def_StepMachines_Prog_NetVal
import Definitions.hex_04.hex_b7.Def_StepMachines_Prog_Count
import Definitions.hex_5e.hex_7b.Def_StepMachines_Math_SatNet
import Definitions.hex_7e.hex_c0.Def_CountKSatRate_Brute
import Definitions.hex_7e.hex_c0.Def_CountKSatRate_Brute
import Definitions.hex_32.hex_c1.Def_CountKSat_Top_Count
import Definitions.hex_32.hex_c1.Def_CountKSat_Top_Count
import Theorems.hex_cc.hex_2e.Thm_Groundwork_PolyT_all
attribute [local fun_prop] Groundwork.PolyT.all


set_option autoImplicit false
section
namespace ClauseBound.Alg.TopVal
open Groundwork Groundwork.Prog Groundwork.Prog.NetE Groundwork.Prog.Count PaddedDescent PaddedDescent.F CountKSat
end ClauseBound.Alg.TopVal


