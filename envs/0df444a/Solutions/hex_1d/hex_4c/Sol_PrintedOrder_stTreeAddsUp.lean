-- Prove2me | solution 1 for PrintedOrder.stTreeAddsUp
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-05T11:38:55.650624+00:00
-- url     : https://prove2.me/submissions/805385bc-2b42-4665-b764-c2bc10a338dc

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_15.hex_f4.Def_PrintedOrder_Defs
import Definitions.hex_5b.hex_a6.Def_SplitCount_Disjoint
import Definitions.hex_13.hex_51.Def_SplitCount_Tree
import Definitions.hex_3b.hex_ad.Def_SparsificationLemma_One
import Mathlib.Tactic
import Definitions.hex_e0.hex_67.Def_PrintedOrder_AddUp
import Theorems.hex_b6.hex_6b.Thm_PrintedOrder_stAddUp
import Theorems.hex_d4.hex_84.Thm_PrintedOrder_stCovered
import Theorems.hex_03.hex_6d.Thm_PrintedOrder_stRootSame
import Theorems.hex_f5.hex_37.Thm_PrintedOrder_treeAddsUpFrom
import Theorems.hex_21.hex_b9.Thm_SplitCount_stDisjointLeaves


set_option autoImplicit false
section
section
open PrintedOrder
open Groundwork Groundwork.Prog Groundwork.Sparsify CountKSat SplitCount
namespace PrintedOrder
theorem _root_.solution : StTreeAddsUp := treeAddsUpFrom stDisjointLeaves stCovered stRootSame stAddUp
end PrintedOrder
