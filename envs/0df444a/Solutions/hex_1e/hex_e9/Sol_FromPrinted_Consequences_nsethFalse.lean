-- Prove2me | solution 1 for FromPrinted.Consequences.nsethFalse
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-05T12:30:52.077303+00:00
-- url     : https://prove2.me/submissions/0c192ae7-0de2-40ac-a7ea-7b5228cf93e2

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_2c.hex_67.Def_FromPrinted_SatDefs
import Definitions.hex_8e.hex_7e.Def_FromPrinted_Core
import Definitions.hex_57.hex_8e.Def_FromPrinted_SplitSat
import Definitions.hex_d4.hex_24.Def_Eight_ViaGrouping_CorNSETH
import Definitions.hex_58.hex_79.Def_CountKSat_InOut
import Definitions.hex_12.hex_fd.Def_WidthK_Decode
import Definitions.hex_b6.hex_a2.Def_FromPrinted_Verifier
import Theorems.hex_ea.hex_29.Thm_FromPrinted_Consequences_stVerifier
import Theorems.hex_c3.hex_b9.Thm_FromPrinted_Consequences_stSmallWidths
import Theorems.hex_3d.hex_7c.Thm_FromPrinted_Consequences_nsethFrom

set_option autoImplicit false
section
section
open Groundwork Groundwork.Prog CountKSat Paper Eight Eight.ViaGrouping
open SplitSat hiding core3 StCore3Eq StCore3 SATsplit StSATsplit StTiedTM StTiedThreeTM ThreeSatStatement
open FromPrinted.SplitSat
open FromPrinted FromPrinted.Consequences
namespace FromPrinted.Consequences
theorem _root_.solution : NsethFalse := nsethFrom stVerifier stSmallWidths
end FromPrinted.Consequences
