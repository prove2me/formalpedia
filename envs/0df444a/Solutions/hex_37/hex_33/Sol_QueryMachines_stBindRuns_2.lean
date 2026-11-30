-- Prove2me | solution 2 for QueryMachines.stBindRuns
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-05T07:18:37.331741+00:00
-- url     : https://prove2.me/submissions/5a89661e-3017-4868-b42a-e5ad1fffbd9d

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_4b.hex_5d.Def_QueryMachines_CombRunsStatement
import Definitions.hex_e3.hex_fd.Def_QueryMachines_Runs
import Mathlib.Tactic
import Definitions.hex_2f.hex_4a.Def_QueryMachines_CombRuns
import Theorems.hex_35.hex_1a.Thm_QueryMachines_QueryMachine_bind_reaches

set_option autoImplicit false
section
section
open QueryMachines
open Groundwork Finset QueryMachine
namespace QueryMachines
theorem _root_.solution : StBindRuns := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h h' => bind_reaches h h'
end QueryMachines
