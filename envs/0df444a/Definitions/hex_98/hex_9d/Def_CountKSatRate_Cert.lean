-- Prove2me | Definitions.hex_98.hex_9d.Def_CountKSatRate_Cert
-- name    : CountKSatRate_Cert
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-04T22:51:05.674224+00:00
-- url     : https://prove2.me/theorems/989dcf6a-6fad-4549-b9b7-4534d0867b91
-- title:
--   Cert
-- statement:
--   Definitions and structural lemmas for Cert, from Anthropic’s pinned ETH development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/consequences/CountKSatRate/Cert.lean

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_9b.hex_3b.Def_CountKSatRate_Interfaces
import Definitions.hex_54.hex_c1.Def_CountKSat_Poly
import Definitions.hex_58.hex_79.Def_CountKSat_InOut
import Definitions.hex_b5.hex_0e.Def_PaddedDescent_F_CertA
import Definitions.hex_0c.hex_7b.Def_PaddedDescent_F_CertNet
import Definitions.hex_46.hex_c9.Def_PaddedDescent_Col_CertG
import Definitions.hex_92.hex_6d.Def_PaddedDescent_F_CertSide
import Definitions.hex_fb.hex_b4.Def_PaddedDescent_F_CertGrid
import Definitions.hex_d4.hex_50.Def_PaddedDescent_F_CertMark
set_option autoImplicit false
section
section
@[expose] section
namespace CountKSatRate
open Groundwork Groundwork.Prog Groundwork.Sparsify CountKSat CountKSat.Poly PaddedDescent PaddedDescent.F PaddedDescent.F.CertTop
open WidthK (theta)
namespace Cert
variable {α σ : Type} [Enc α]
end Cert
open Cert
end CountKSatRate


