-- Prove2me | solution 1 for PrintedOrder.stHosted
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-05T11:44:50.62177+00:00
-- url     : https://prove2.me/submissions/a75df70f-a8c1-428c-a8f4-7b5e37953dbf

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_15.hex_f4.Def_PrintedOrder_Defs
import Definitions.hex_ab.hex_97.Def_SplitSat_Main
import Definitions.hex_b7.hex_b6.Def_SplitSat_Procedure
import Definitions.hex_6a.hex_36.Def_SplitSat_Simulate
import Definitions.hex_df.hex_93.Def_WidthK_Top_EndLemmas
import Mathlib.Tactic
import Definitions.hex_98.hex_cf.Def_PrintedOrder_Deciding
import Theorems.hex_62.hex_35.Thm_PrintedOrder_hostedFrom
import Theorems.hex_d7.hex_3d.Thm_SplitSat_stImplication


set_option autoImplicit false
section
section
open PrintedOrder
open Groundwork Groundwork.Prog Paper Eight.ViaGrouping SplitSat
open scoped NNReal ENNReal
namespace PrintedOrder
theorem _root_.solution : StHosted := hostedFrom SplitSat.stImplication
end PrintedOrder
