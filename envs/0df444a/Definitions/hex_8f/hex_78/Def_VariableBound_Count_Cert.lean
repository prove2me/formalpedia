-- Prove2me | Definitions.hex_8f.hex_78.Def_VariableBound_Count_Cert
-- name    : VariableBound_Count_Cert
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-04T23:11:24.605856+00:00
-- url     : https://prove2.me/theorems/8f78a05f-fe27-461a-95f9-a924949bd56f
-- title:
--   Cert
-- statement:
--   Definitions and structural lemmas for Cert, from Anthropic’s pinned ETH development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/variables/VariableBound/Count/Cert.lean

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_0d.hex_90.Def_VariableBound_Count_Defs
import Definitions.hex_c5.hex_94.Def_PaddedDescent_F_FuelCert
set_option autoImplicit false
section
section
@[expose] section
namespace VariableBound.Count
open Groundwork Groundwork.Prog PaddedDescent.F ClauseBound.Alg AppVariables VariableBound.Net
variable {α : Type} [Enc α]
variable {Idx : Type} [Enc Idx] {S : Solver Idx}
end VariableBound.Count
namespace VariableBound
open Groundwork Groundwork.Prog PaddedDescent.F
end VariableBound


