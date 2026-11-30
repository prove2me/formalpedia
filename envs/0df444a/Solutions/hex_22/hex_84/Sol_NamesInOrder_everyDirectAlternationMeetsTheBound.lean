-- Prove2me | solution 1 for NamesInOrder.everyDirectAlternationMeetsTheBound
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-05T10:17:27.751424+00:00
-- url     : https://prove2.me/submissions/34dfcc46-3368-4722-a183-90fc627adf8b

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_90.hex_cb.Def_NamesInOrder_Defs
import Definitions.hex_bc.hex_88.Def_NamesInOrder_Arith
import Definitions.hex_06.hex_cb.Def_NamesInOrder_Chain
import Definitions.hex_4e.hex_c7.Def_NamesInOrder_General
import Definitions.hex_88.hex_9c.Def_MainRoute_GeneralMain
import Definitions.hex_5c.hex_a4.Def_PairsToBound_Main
import Definitions.hex_b7.hex_a4.Def_NamesInOrder_Main
import Theorems.hex_df.hex_66.Thm_NamesInOrder_alternationCostGoesIntoC
import Theorems.hex_e0.hex_c4.Thm_NamesInOrder_everyDirectAlternation_of


set_option autoImplicit false
section
section
open NamesInOrder
open MainRoute PairsToBound
namespace NamesInOrder
theorem _root_.solution : EveryDirectAlternationMeetsTheBound := everyDirectAlternation_of alternationCostGoesIntoC
end NamesInOrder
