-- Prove2me | solution 1 for Printed.asked_f_close
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-05T07:12:05.923663+00:00
-- url     : https://prove2.me/submissions/8e67453a-7bab-40e7-9885-6cc0d185c379

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_d0.hex_06.Def_Printed_Close
import Definitions.hex_82.hex_2f.Def_Printed_Coding
import Definitions.hex_a4.hex_67.Def_Printed_Achievable
import Definitions.hex_06.hex_e7.Def_Eight_ViaGrouping_Display
import Mathlib.Tactic
import Definitions.hex_5c.hex_a0.Def_Printed_GroupingEntry
import Theorems.hex_8c.hex_24.Thm_QueryMachines_QueryMachine_close_query
attribute [local simp] QueryMachines.QueryMachine.close_query



set_option autoImplicit false
section
section
open Printed
open Finset Groundwork Groundwork.Prog Groundwork.Prog.NetE Eight Eight.SecNetworks Eight.ViaGrouping QueryMachines QueryMachines.QueryMachine
namespace Printed
theorem _root_.solution (O : NetQuery → Option ℤ) : (asked.close O).f = Stepped.ofOption fun a : NetInput × FQ => O (Sum.inr (Sum.inr (Sum.inr a.2))) := close_query _ _
end Printed
