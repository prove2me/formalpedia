-- Prove2me | solution 2 for QueryMachines.stMapInRuns
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-05T07:14:06.541353+00:00
-- url     : https://prove2.me/submissions/41a7a6f8-2409-465c-822a-98e124ae0f55

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_4b.hex_5d.Def_QueryMachines_CombRunsStatement
import Definitions.hex_e3.hex_fd.Def_QueryMachines_Runs
import Mathlib.Tactic
import Definitions.hex_2f.hex_4a.Def_QueryMachines_CombRuns
import Theorems.hex_7e.hex_db.Thm_QueryMachines_QueryMachine_mapIn_reaches
import Theorems.hex_a0.hex_fe.Thm_Groundwork_Stepped_mapIn_reaches


set_option autoImplicit false
section
section
open QueryMachines
open Groundwork Finset QueryMachine
namespace QueryMachines
theorem _root_.solution : StMapInRuns := fun _ _ _ _ _ _ _ _ _ _ _ _ _ h => mapIn_reaches h
end QueryMachines
