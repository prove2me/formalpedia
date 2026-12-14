-- Prove2me | solution 3 for ClauseBound.Gen.Pick.K_succ
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T06:34:15.001493+00:00
-- url     : https://prove2.me/submissions/443d91d9-8bc6-453b-ab53-def9d0437523

import Mathlib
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
set_option maxHeartbeats 120000
theorem solution (x₀ l : ℕ) : K x₀ (l + 1) = g x₀ l ^ 2 := by
  try intros
  first | rfl | trivial | assumption | omega | ring | abel | norm_num | positivity | exact mul_self_nonneg _ | linarith | exact le_rfl | exact bot_le | decide | simp | simp_all
