-- Prove2me | solution 1 for P2M_ClauseBound_ParityChecks_Params_Big___ge_9297678cfbb5
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-04T16:12:09.913976+00:00
-- url     : https://prove2.me/submissions/641c0055-fad3-492f-8643-f125c3082b59

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_d3.hex_90.Def_ClauseBound_ParityChecks_RunDefs
import Definitions.hex_88.hex_59.Def_ClauseBound_Rec_Few
import Definitions.hex_20.hex_5c.Def_ClauseBound_ParityChecks_Params
import Theorems.hex_7d.hex_6a.Thm_ClauseBound_ParityChecks_Params_Big_t_pos
import Theorems.hex_32.hex_63.Thm_P2M_ClauseBound_ParityChecks_Params_Big_hA__29d1a60c342c

set_option autoImplicit false
section
section
open ClauseBound ClauseBound.ParityChecks
open Finset _root_.ParityChecks
open Params
open ClauseBound.ParityChecks.Params
open ClauseBound.ParityChecks.Params.Big
variable {c n Δ m ℓ t : ℕ} (b : Big c n Δ m ℓ t)
include b
namespace ClauseBound.ParityChecks.Params.Big
theorem _root_.solution : 84 ≤ ℓ := by
  have := b.hA'; have := b.t_pos; omega
end ClauseBound.ParityChecks.Params.Big
