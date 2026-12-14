-- Prove2me | solution 2 for Groundwork.Grid.mixed_lt
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T03:22:33.68148+00:00
-- url     : https://prove2.me/submissions/4c8d8592-c392-45c9-be69-9f74ef35c82c

import Mathlib
/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_0d.hex_26.Def_StepMachines_Prog_GridDefs
import Definitions.hex_c5.hex_aa.Def_StepMachines_Prog_Chunks
import Definitions.hex_79.hex_3e.Def_Groundwork_Grid_Expand
import Definitions.hex_e6.hex_04.Def_StepMachines_Math_Digits
set_option autoImplicit false
section
section
open Groundwork Groundwork.Grid
open Finset
open Groundwork.Prog (digit nRect)
theorem solution {m n x y : ℕ} (hx : x < m) (hy : y < n) : x * n + y < m * n := by
  try intros
  first
  | exact le_rfl
  | exact bot_le
  | exact le_top
  | omega
  | linarith
  | nlinarith
  | norm_num
  | positivity
  | exact mul_self_nonneg _
  | (simp only [← sq]; positivity)
  | gcongr
  | (simp_all; first | omega | linarith | nlinarith | positivity | gcongr | norm_num)
  | grind
  | aesop
