-- Prove2me | solution 1 for Eight.ViaGrouping.corCircuitsInf_of
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-05T11:52:21.291984+00:00
-- url     : https://prove2.me/submissions/ed608761-6e83-418e-a1d7-863d59926a61

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_c8.hex_1b.Def_Eight_Cor_ENP
import Definitions.hex_43.hex_8e.Def_Eight_ViaGrouping_CorDefs2
import Definitions.hex_e9.hex_11.Def_Eight_ViaGrouping_CorGraph
import Mathlib.Tactic
import Definitions.hex_93.hex_7c.Def_Eight_ViaGrouping_CorENP
import Theorems.hex_8a.hex_9f.Thm_Eight_ViaGrouping_corCircuits_of
import Theorems.hex_a6.hex_b7.Thm_CircuitLowerBound_corCircuits_of
import Theorems.hex_7c.hex_f9.Thm_ENP_infinitely_often


set_option autoImplicit false
section
section
open Eight Eight.ViaGrouping
open ENP Groundwork Turing CircuitLowerBound
namespace Eight.ViaGrouping
theorem _root_.solution (hEng : StEngine) : ENP.CorCircuitsInf :=
  let ⟨L, h1, h2⟩ := corCircuits_of hEng
  ⟨L, h1, ENP.infinitely_often h2⟩
end Eight.ViaGrouping
