-- Prove2me | solution 1 for Printed.endStatements_of
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-05T11:51:33.432483+00:00
-- url     : https://prove2.me/submissions/9e213bbb-0b4e-4a6d-971c-1ebebaf8f060

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_51.hex_75.Def_Printed_Proof
import Definitions.hex_95.hex_10.Def_Printed_LevelFrom
import Definitions.hex_37.hex_16.Def_Printed_Grouping
import Definitions.hex_2f.hex_9b.Def_Variance_Grouping
import Definitions.hex_38.hex_15.Def_Exits_End
import Definitions.hex_04.hex_fc.Def_Value_End
import Definitions.hex_75.hex_81.Def_Suffices_Main
import Definitions.hex_b7.hex_1c.Def_Enumerate_Enumeration
import Definitions.hex_bb.hex_4e.Def_Printed_End
import Theorems.hex_33.hex_b3.Thm_Groundwork_Prog_Evaluator_Correct_mono
import Theorems.hex_3f.hex_fb.Thm_Groundwork_Prog_PNet_Presents_mono
import Theorems.hex_24.hex_b0.Thm_Groundwork_Stepped_Reaches_mono
import Theorems.hex_5c.hex_d1.Thm_Groundwork_Stepped_Runs_mono
import Theorems.hex_b3.hex_da.Thm_Groundwork_TM_Frag_Within_mono
import Theorems.hex_4a.hex_62.Thm_Paper_Achievable_mono
import Theorems.hex_47.hex_12.Thm_Printed_AchievedBy_mono
import Theorems.hex_d6.hex_4f.Thm_Printed_eStarZero_from
import Theorems.hex_4e.hex_c2.Thm_Printed_groupingLemma_of
import Theorems.hex_05.hex_c4.Thm_Printed_levelProposition_from
import Theorems.hex_d0.hex_f0.Thm_Printed_stAlgorithm_of
import Theorems.hex_fc.hex_77.Thm_Printed_stAnswerEachQuery
import Theorems.hex_b0.hex_56.Thm_Printed_stClique_from
import Theorems.hex_a3.hex_b3.Thm_Printed_stCountCost_of
import Theorems.hex_cb.hex_0d.Thm_Printed_stDecides_of
import Theorems.hex_71.hex_b1.Thm_Printed_stEveryEta_from
import Theorems.hex_83.hex_6b.Thm_Printed_stGroupingPoly
import Theorems.hex_a2.hex_72.Thm_Printed_stGroupingTied_of
import Theorems.hex_c4.hex_91.Thm_Printed_stHalf
import Theorems.hex_10.hex_3f.Thm_Printed_stMono
import Theorems.hex_15.hex_7f.Thm_Printed_stOnProcedures
import Theorems.hex_a2.hex_e2.Thm_Printed_stProofNamed_of
import Theorems.hex_6a.hex_54.Thm_Printed_threeSat_by_algorithm_of
import Theorems.hex_03.hex_25.Thm_Printed_threeSat_through_eStar_of
import Theorems.hex_86.hex_ab.Thm_QueryMachines_QueryMachine_Reaches_mono
import Theorems.hex_98.hex_b7.Thm_QueryMachines_QueryMachine_Runs_mono
import Theorems.hex_67.hex_cb.Thm_QueryMachines_QueryMachine_WithinFrom_mono
import Theorems.hex_73.hex_a2.Thm_QueryMachines_QueryMachine_Within_mono
import Theorems.hex_51.hex_85.Thm_QueryMachines_stMono
import Theorems.hex_fd.hex_05.Thm_Sat3_DecidesTM_mono
import Theorems.hex_ec.hex_f1.Thm_Sat3_InRateTM_mono
import Theorems.hex_0f.hex_20.Thm_Sat3_InTimeTM_mono


set_option autoImplicit false
section
section
open Printed
namespace Printed
theorem _root_.solution (hSearch : Eight.ViaGrouping.StSearch) (hStops : Exits.StSearchStops) (hValue : Value.StValueEqualsZ) (hSuffices : Suffices.StSuffices) (hEnumeration : Enumerate.StEnumeration) : EndStatements :=
  have hG : StGroupingTied := stGroupingTied_of hSearch hStops hValue
  have hC : StClique := stClique_from hG
  have hAlg : StAlgorithm := stAlgorithm_of hSuffices (stCountCost_of hC hG stGroupingPoly stOnProcedures)
  have hDec : StDecides := stDecides_of hAlg hEnumeration
  have hPN : StProofNamed := stProofNamed_of hSuffices hG stGroupingPoly stOnProcedures
  { mono := stMono
    half := stHalf
    answerEachQuery := stAnswerEachQuery
    groupingLemma := groupingLemma_of hG
    levelProposition := levelProposition_from hG
    eStarZero := eStarZero_from hG
    everyEta := stEveryEta_from hG
    clique := hC
    enumeration := hEnumeration
    proofNamed := hPN
    algorithm := hAlg
    decides := hDec
    through_eStar := threeSat_through_eStar_of (stEveryEta_from hG) hEnumeration hPN
    by_algorithm := threeSat_by_algorithm_of hDec }
end Printed
