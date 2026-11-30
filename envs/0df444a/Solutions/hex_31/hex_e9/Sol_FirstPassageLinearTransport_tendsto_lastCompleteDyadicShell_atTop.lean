-- Prove2me | solution 1 for FirstPassageLinearTransport.tendsto_lastCompleteDyadicShell_atTop
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-26T13:36:36.231993+00:00
-- url     : https://prove2.me/submissions/73f9fd39-e276-4ffc-bf19-73efeef2ac21

import Definitions.hex_f0.hex_d9.Def_FirstPassageLinearTransport_SharpJointExceptionalOrders
import Definitions.hex_c3.hex_c0.Def_FirstPassageLinearTransport_CriticalEndpointConsequences
import Definitions.hex_d3.hex_59.Def_FirstPassageLinearTransport_FixedJointExceptionalOrder
import Theorems.hex_e0.hex_b7.Thm_FirstPassageLinearTransport_tendsto_natLogTwo_atTop


set_option autoImplicit true
open FirstPassageLinearTransport
open Filter
open scoped Real Topology
noncomputable section
namespace FirstPassageLinearTransport
theorem _root_.solution :
    Tendsto lastCompleteDyadicShell atTop atTop := by
  exact (tendsto_sub_atTop_nat 1).comp tendsto_natLogTwo_atTop
end FirstPassageLinearTransport
