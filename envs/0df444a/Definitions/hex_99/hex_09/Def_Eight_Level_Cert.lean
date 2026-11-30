-- Prove2me | Definitions.hex_99.hex_09.Def_Eight_Level_Cert
-- name    : Eight_Level_Cert
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-04T22:48:09.818213+00:00
-- url     : https://prove2.me/theorems/99093315-6615-4876-839f-688d149f92e8
-- title:
--   Cert
-- statement:
--   Definitions and structural lemmas for Cert, from Anthropic’s pinned ETH development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/networks/Eight/Level/Cert.lean

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_f4.hex_b8.Def_Eight_Level_Defs
import Definitions.hex_1d.hex_27.Def_ClauseBound_Alg_CertGridG
import Definitions.hex_6c.hex_c5.Def_ClauseBound_Alg_CertLevel
import Definitions.hex_cc.hex_b3.Def_ToTuring_Poly_GridSide
set_option autoImplicit false
section
section
@[expose] section
namespace Eight.Level
open Groundwork Groundwork.Prog Groundwork.Grid PaddedDescent.F ClauseBound.Alg Stepped
namespace Cert
variable {C : Type} [Enc C] {lam : C → ℕ}
end Cert
end Eight.Level


