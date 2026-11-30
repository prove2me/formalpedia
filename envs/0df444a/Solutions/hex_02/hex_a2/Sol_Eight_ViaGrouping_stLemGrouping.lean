-- Prove2me | solution 1 for Eight.ViaGrouping.stLemGrouping
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-05T08:17:58.594966+00:00
-- url     : https://prove2.me/submissions/14de43a6-70bb-4351-a384-ae50587a9662

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_83.hex_8b.Def_Eight_ViaGrouping_Search
import Definitions.hex_73.hex_d9.Def_Eight_ViaGrouping_Keeps
import Definitions.hex_4c.hex_e9.Def_Eight_ViaGrouping_Table
import Definitions.hex_3b.hex_6f.Def_Eight_ViaGrouping_Main
import Definitions.hex_22.hex_19.Def_Eight_ViaGrouping_LemGrouping
import Theorems.hex_30.hex_48.Thm_Eight_ViaGrouping_stLemGrouping_of
import Theorems.hex_a9.hex_67.Thm_Eight_ViaGrouping_stSearch
import Theorems.hex_af.hex_6b.Thm_Eight_ViaGrouping_stTable
import Theorems.hex_ee.hex_74.Thm_Eight_ViaGrouping_stValue


set_option autoImplicit false
section
section
open Eight Eight.ViaGrouping
namespace Eight.ViaGrouping
theorem _root_.solution : StLemGrouping := stLemGrouping_of stSearch stTable stValue
end Eight.ViaGrouping
