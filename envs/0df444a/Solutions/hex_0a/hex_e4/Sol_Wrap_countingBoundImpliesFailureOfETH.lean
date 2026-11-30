-- Prove2me | solution 1 for Wrap.countingBoundImpliesFailureOfETH
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-05T05:19:46.105736+00:00
-- url     : https://prove2.me/submissions/39e03875-62f3-4f80-b530-7d36aa633c7c

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_ab.hex_1f.Def_Wrap_Defs
import Definitions.hex_13.hex_89.Def_Wrap_CodingExists
import Definitions.hex_6d.hex_35.Def_Wrap_Sim
import Definitions.hex_15.hex_fa.Def_Wrap_FrontEnd
import Definitions.hex_a2.hex_3c.Def_Wrap_Arith
import Definitions.hex_a7.hex_9f.Def_Wrap_ArithRate
import Definitions.hex_c2.hex_b3.Def_WidthThree_Rates
import Definitions.hex_ef.hex_4a.Def_VariableBound_Paper_MainTheorem
import Definitions.hex_25.hex_0d.Def_VariableBound_Paper_Arith
import Definitions.hex_48.hex_25.Def_VariableBound_Paper_Rename_End
import Definitions.hex_a5.hex_c3.Def_Wrap_Main
import Theorems.hex_54.hex_bc.Thm_Wrap_counterCanBeWrappedAndEveryWrapperDecides
import Theorems.hex_60.hex_40.Thm_Wrap_oneMachineEveryDeltaAndETHFails_of

set_option autoImplicit false
section
section
open Wrap
open Turing Groundwork
open scoped NNReal
namespace Wrap
theorem _root_.solution : CountingBoundImpliesFailureOfETH := fun ⟨M, C, hfin, hM⟩ =>
  let ⟨⟨pre, N, q, hpre, hN, hW⟩, hall⟩ := counterCanBeWrappedAndEveryWrapperDecides M C hfin hM
  oneMachineEveryDeltaAndETHFails_of hN (hall pre hpre.2 N q hW).1
end Wrap
