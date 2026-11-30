-- Prove2me | solution 1 for FixedWidth.countsFromPieces
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-05T12:46:14.252195+00:00
-- url     : https://prove2.me/submissions/a794feec-5ff5-4547-99d7-1bc7e23fe2de

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_82.hex_1a.Def_FixedWidthSteps_Numbers
import Definitions.hex_bb.hex_80.Def_FixedWidthSteps_Small
import Definitions.hex_5e.hex_27.Def_FixedWidthSteps_Hypothesis
import Definitions.hex_b0.hex_68.Def_FixedWidthSteps_Choice
import Definitions.hex_7f.hex_30.Def_FixedWidthSteps_Sentence
import Definitions.hex_9f.hex_5c.Def_PairsToBound_Pairs
import Definitions.hex_8a.hex_06.Def_PairsToBound_Width
import Definitions.hex_e3.hex_16.Def_PairsToBound_FrontEnd
import Definitions.hex_40.hex_b4.Def_PairsToBound_Exhaust
import Definitions.hex_38.hex_51.Def_TwoMachines_Main
import Definitions.hex_fb.hex_9e.Def_RecursionToBound_Main
import Definitions.hex_a6.hex_58.Def_OccurM_Main
import Definitions.hex_f3.hex_1b.Def_GeneralPieces_ThmRunningTime
import Definitions.hex_3f.hex_64.Def_FixedWidthSteps_Main
import Theorems.hex_b2.hex_c2.Thm_FixedWidthSteps_hypothesisHolds
import Theorems.hex_c6.hex_13.Thm_FixedWidthSteps_everyChoiceCounts
import Theorems.hex_36.hex_d8.Thm_FixedWidthSteps_rateOfThePairs
import Theorems.hex_1e.hex_0a.Thm_FixedWidthSteps_sentenceFromTheSteps
import Theorems.hex_8f.hex_ad.Thm_PairsToBound_exhaustiveMachineExists
import Theorems.hex_53.hex_6a.Thm_PairsToBound_frontEndAndTestExist
import Theorems.hex_59.hex_06.Thm_RecursionToBound_thmVariablesAWithNumberBetween
import Theorems.hex_3d.hex_8f.Thm_TwoMachines_everyTwoMachinesCanBeChosenBetween


set_option autoImplicit false
section
section
open FixedWidth
open FixedWidthSteps
namespace FixedWidth
theorem _root_.solution : CountsFromPieces :=
  sentenceFromTheSteps RecursionToBound.thmVariablesAWithNumberBetween hypothesisHolds rateOfThePairs TwoMachines.everyTwoMachinesCanBeChosenBetween PairsToBound.frontEndAndTestExist PairsToBound.exhaustiveMachineExists
    everyChoiceCounts
end FixedWidth
