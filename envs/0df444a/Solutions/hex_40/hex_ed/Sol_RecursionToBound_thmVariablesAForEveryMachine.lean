-- Prove2me | solution 1 for RecursionToBound.thmVariablesAForEveryMachine
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-05T12:32:17.349289+00:00
-- url     : https://prove2.me/submissions/997e6e93-fa40-46dd-80e8-5e41ebbd64b7

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_12.hex_be.Def_RecursionToBound_Defs
import Definitions.hex_02.hex_bd.Def_RecursionToBound_Numbers
import Definitions.hex_43.hex_e9.Def_RecursionToBound_OneOutput
import Definitions.hex_5a.hex_5d.Def_RecursionToBound_Exponent
import Definitions.hex_70.hex_c2.Def_RecursionToBound_Cert_Top
import Definitions.hex_f8.hex_0c.Def_RecursionToBound_Guard
import Definitions.hex_8e.hex_7c.Def_RecursionToBound_Tree
import Definitions.hex_5a.hex_72.Def_RecursionToBound_Correct
import Definitions.hex_d5.hex_6a.Def_RecursionToBound_End
import Definitions.hex_fb.hex_9e.Def_RecursionToBound_Main
import Theorems.hex_cc.hex_e8.Thm_RecursionToBound_countIsRight
import Theorems.hex_34.hex_de.Thm_RecursionToBound_countIsPolynomialTime
import Theorems.hex_89.hex_5a.Thm_RecursionToBound_planFailsOnlyAboveN
import Theorems.hex_23.hex_6c.Thm_RecursionToBound_thmVariablesAForEveryMachine_of
import Theorems.hex_ce.hex_8a.Thm_RecursionToBound_widthOnTheCode


set_option autoImplicit false
section
section
open RecursionToBound
namespace RecursionToBound
theorem _root_.solution : ThmVariablesAForEveryMachine :=
  thmVariablesAForEveryMachine_of countIsRight countIsPolynomialTime planFailsOnlyAboveN widthOnTheCode
end RecursionToBound
