-- Prove2me | solution 1 for ExplicitCost.solverStep
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-05T11:44:33.71465+00:00
-- url     : https://prove2.me/submissions/87a04833-f1bd-4094-ae54-154bb5f14354

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_73.hex_6d.Def_CountedRecursion_Base
import Definitions.hex_2b.hex_10.Def_CountedRecursion_BothNetworks
import Definitions.hex_63.hex_67.Def_CountedRecursion_ChildIsGood
import Definitions.hex_38.hex_5c.Def_CountedRecursion_ProcedureCost
import Definitions.hex_9d.hex_d0.Def_CountedRecursion_SolverStep
import Definitions.hex_3f.hex_f5.Def_CountedRecursion_Meets
import Definitions.hex_01.hex_2f.Def_CountedRecursion_Expansion
import Definitions.hex_5d.hex_62.Def_CountedRecursion_Totals
import Definitions.hex_33.hex_74.Def_CountedRecursion_CaseTwo
import Definitions.hex_9a.hex_60.Def_CountedRecursion_LabelCrude
import Definitions.hex_86.hex_3b.Def_CountedRecursion_TotalCount
import Definitions.hex_3a.hex_33.Def_CountedRecursion_TotalRoom
import Definitions.hex_9f.hex_ac.Def_CountedRecursion_RoomWithin
import Definitions.hex_fa.hex_3d.Def_CountedRecursion_RecursionDefs
import Definitions.hex_49.hex_75.Def_CountedRecursion_Answers
import Definitions.hex_3e.hex_15.Def_CountedRecursion_PolyAll
import Definitions.hex_5f.hex_2f.Def_CountedRecursion_EndCounted
import Definitions.hex_08.hex_2f.Def_CountedRecursion_EndPlugged
import Definitions.hex_d1.hex_34.Def_CountedRecursion_EndSolves
import Definitions.hex_fd.hex_2c.Def_ExplicitCost_Cost
import Definitions.hex_68.hex_51.Def_ExplicitCost_GroupingCall
import Definitions.hex_77.hex_fb.Def_ExplicitCost_GroupingNumbers
import Definitions.hex_04.hex_fc.Def_Value_End
import Definitions.hex_29.hex_05.Def_Tower_TowerRuns
import Definitions.hex_b7.hex_0a.Def_PiecesCounted_Oracle
import Definitions.hex_ee.hex_c0.Def_PiecesCounted_Assume
import Definitions.hex_26.hex_d4.Def_CountedRecursion_Main
import Theorems.hex_4b.hex_9e.Thm_ExplicitCost_bothNetworks
import Theorems.hex_cc.hex_f2.Thm_ExplicitCost_caseTwoApplies
import Theorems.hex_e5.hex_b1.Thm_ExplicitCost_crudeBounds
import Theorems.hex_69.hex_83.Thm_ExplicitCost_expansion
import Theorems.hex_9d.hex_9a.Thm_ExplicitCost_groupingWithCall
import Theorems.hex_e5.hex_05.Thm_ExplicitCost_labelLengthIsL
import Theorems.hex_25.hex_12.Thm_ExplicitCost_numbersRun
import Theorems.hex_57.hex_dd.Thm_ExplicitCost_patternsFew
import Theorems.hex_17.hex_96.Thm_ExplicitCost_solverStepFrom
import Theorems.hex_19.hex_55.Thm_QueryMachines_stSubstWithin
import Theorems.hex_48.hex_4c.Thm_Value_stValueEqualsZ


set_option autoImplicit false
section
section
open ExplicitCost
open QueryMachines
namespace ExplicitCost
theorem _root_.solution : SolverStep := solverStepFrom numbersRun expansion patternsFew groupingWithCall labelLengthIsL Value.stValueEqualsZ bothNetworks caseTwoApplies crudeBounds stSubstWithin
end ExplicitCost
