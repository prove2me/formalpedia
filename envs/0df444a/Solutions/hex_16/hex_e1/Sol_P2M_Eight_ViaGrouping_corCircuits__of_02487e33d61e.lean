-- Prove2me | solution 1 for P2M_Eight_ViaGrouping_corCircuits__of_02487e33d61e
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-05T11:40:33.152135+00:00
-- url     : https://prove2.me/submissions/7b8cbd4f-6bf6-42af-9816-4204e32629e1

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_c8.hex_1b.Def_Eight_Cor_ENP
import Definitions.hex_43.hex_8e.Def_Eight_ViaGrouping_CorDefs2
import Definitions.hex_e9.hex_11.Def_Eight_ViaGrouping_CorGraph
import Mathlib.Tactic
import Definitions.hex_93.hex_7c.Def_Eight_ViaGrouping_CorENP
import Theorems.hex_d5.hex_b5.Thm_Eight_ViaGrouping_stAlg_from
import Theorems.hex_e8.hex_ce.Thm_CircuitLowerBound_stChain
import Theorems.hex_c6.hex_b0.Thm_CircuitLowerBound_stCode
import Theorems.hex_5c.hex_e0.Thm_CircuitLowerBound_stGreedy
import Theorems.hex_70.hex_a8.Thm_CircuitLowerBound_stTab
import Theorems.hex_47.hex_33.Thm_CircuitLowerBound_stVars
import Theorems.hex_8b.hex_66.Thm_P2M_CircuitLowerBound_corCircuits__of_9b88f614dd99
import Theorems.hex_c8.hex_c4.Thm_P2M_CircuitLowerBound_stENP__443f046b8760


set_option autoImplicit false
section
section
open Eight Eight.ViaGrouping
open ENP Groundwork Turing CircuitLowerBound
namespace Eight.ViaGrouping
theorem _root_.solution (hEng : StEngine) : ENP.CorCircuits' := CircuitLowerBound.corCircuits'_of stTab stCode stChain stVars stGreedy (stAlg_from hEng) stENP'
end Eight.ViaGrouping
