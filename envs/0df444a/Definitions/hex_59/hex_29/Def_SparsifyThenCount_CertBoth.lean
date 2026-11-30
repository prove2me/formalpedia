-- Prove2me | Definitions.hex_59.hex_29.Def_SparsifyThenCount_CertBoth
-- name    : SparsifyThenCount_CertBoth
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-05T08:11:14.710949+00:00
-- url     : https://prove2.me/theorems/59293cad-e391-4ac5-bca1-1eb5f9bea62e
-- title:
--   Cert Both
-- statement:
--   Definitions and structural lemmas for Cert Both, from Anthropic’s pinned ETH development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/variables/SparsifyThenCount/CertBoth.lean

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_6e.hex_31.Def_SparsifyThenCount_Defs
import Definitions.hex_ed.hex_34.Def_SparsifyThenCount_CertTop
import Definitions.hex_7a.hex_4b.Def_UniformInK_Cert_Both
import Definitions.hex_1d.hex_2f.Def_ClauseBound_Alg_Decode
import Definitions.hex_17.hex_83.Def_ClauseBound_Alg_CertTop
import Definitions.hex_46.hex_c9.Def_PaddedDescent_Col_CertG
set_option autoImplicit false
section
section
@[expose] section
namespace SparsifyThenCount
open Groundwork Groundwork.Prog PaddedDescent PaddedDescent.F CountKSat CountKSatRate ClauseBound.Alg ClauseBound.TopN ClauseBound.ParityChecks UniformInK UniformInK.CertBoth VariableBound
end SparsifyThenCount


