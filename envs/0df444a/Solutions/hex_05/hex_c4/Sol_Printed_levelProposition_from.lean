-- Prove2me | solution 1 for Printed.levelProposition_from
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-05T11:34:06.860193+00:00
-- url     : https://prove2.me/submissions/b7f32ab6-3ed6-41c7-89b0-d85ca6bdaa4e

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_c5.hex_77.Def_Printed_LevelSentences
import Definitions.hex_7e.hex_36.Def_Printed_LevelPoly
import Definitions.hex_c3.hex_13.Def_Printed_GroupingPoly
import Definitions.hex_95.hex_10.Def_Printed_LevelFrom
import Theorems.hex_02.hex_a6.Thm_Printed_stLevelPoly
import Theorems.hex_5b.hex_da.Thm_Printed_stLevelTied_from
import Theorems.hex_4b.hex_c2.Thm_Printed_levelProposition_of


set_option autoImplicit false
section
section
open Printed
namespace Printed
theorem _root_.solution (hG : StGroupingTied) : LevelProposition := levelProposition_of (stLevelTied_from hG) stLevelPoly
end Printed
