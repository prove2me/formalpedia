-- Prove2me | solution 1 for ClauseBound.Inst.Half.Cert.partH_polyT
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-05T07:32:58.632085+00:00
-- url     : https://prove2.me/submissions/ec6e4acb-c46f-4543-8c78-5efee06c6bb2

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_cf.hex_6f.Def_ClauseBound_Inst_Half
import Definitions.hex_99.hex_eb.Def_ClauseBound_Inst_CertHalfPart
import Definitions.hex_5d.hex_6e.Def_ClauseBound_Inst_CertHalfTab
import Definitions.hex_9b.hex_fe.Def_ClauseBound_Inst_CertHalfSmall
import Definitions.hex_f9.hex_50.Def_ClauseBound_Inst_CertHalf
import Theorems.hex_4c.hex_6f.Thm_ClauseBound_Inst_Half_Cert_partH_polyT_of
import Theorems.hex_be.hex_8e.Thm_ClauseBound_Inst_Half_Cert_stTopF
import Theorems.hex_d5.hex_22.Thm_ClauseBound_Inst_Half_Cert_stBotF

set_option autoImplicit false
section
section
open ClauseBound ClauseBound.Inst ClauseBound.Inst.Half ClauseBound.Inst.Half.Cert
open Groundwork PaddedDescent.F ClauseBound.Alg ClauseBound.Inst.Rec
variable {α : Type} [Enc α]
namespace ClauseBound.Inst.Half.Cert
theorem _root_.solution (c₀ : ℕ) (top : Bool) : PolyT (partH c₀ top) := partH_polyT_of stTopF stBotF c₀ top
end ClauseBound.Inst.Half.Cert
