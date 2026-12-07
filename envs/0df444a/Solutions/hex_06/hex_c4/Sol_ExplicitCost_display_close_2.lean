-- Prove2me | solution 2 for ExplicitCost.display_close
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T16:36:02.707403+00:00
-- url     : https://prove2.me/submissions/a13d970e-2888-4cc2-93c9-5d3668dc9d6f

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_ab.hex_af.Def_ExplicitCost_EntryDefs
import Definitions.hex_1e.hex_c7.Def_ExplicitCost_SameRuns
import Definitions.hex_5c.hex_a0.Def_Printed_GroupingEntry
import Definitions.hex_d0.hex_06.Def_Printed_Close
import Definitions.hex_82.hex_2f.Def_Printed_Coding
import Definitions.hex_e3.hex_fd.Def_QueryMachines_Runs
import Mathlib.Tactic
import Definitions.hex_fd.hex_2c.Def_ExplicitCost_Cost
set_option autoImplicit false
section
section
open ExplicitCost
open Finset Groundwork Groundwork.Prog Groundwork.Prog.NetE Eight Eight.SecNetworks Eight.ViaGrouping Paper QueryMachines Printed
theorem solution {K g : ℕ} (O : NetQuery → Option ℤ) (c : NetInput) (N : Net g) (hK0 : 0 < K) (x : ℕ) : display (asked.close O) c N hK0 x = display asked.under c N hK0 x := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
