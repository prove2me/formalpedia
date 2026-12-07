-- Prove2me | solution 2 for ClauseBound.Gen.Pick.K_succ
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T06:00:50.580554+00:00
-- url     : https://prove2.me/submissions/0221f181-2540-405d-a92b-adbe80b184e1

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_7c.hex_0d.Def_ClauseBound_Gen_Defs
import Definitions.hex_84.hex_7c.Def_ClauseBound_Gen_PartA
import Definitions.hex_c5.hex_94.Def_PaddedDescent_F_FuelCert
import Definitions.hex_cf.hex_e2.Def_ClauseBound_Gen_Pick
set_option autoImplicit false
section
section
open ClauseBound ClauseBound.Gen ClauseBound.Gen.Pick
open Groundwork PaddedDescent.F ClauseBound.Alg Levels.Gen
theorem solution (x₀ l : ℕ) : K x₀ (l + 1) = g x₀ l ^ 2 := by 
  rfl
