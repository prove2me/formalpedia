-- Prove2me | solution 1 for FirstPassageLinearTransport.firstPassageEndpointDisplacement_pos
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-26T12:14:36.249796+00:00
-- url     : https://prove2.me/submissions/09ac5300-962b-465e-ac47-a2ec5ec2ab4d

import Definitions.hex_81.hex_43.Def_FirstPassageLinearTransport_AdjustableEntropyRate
import Definitions.hex_0e.hex_20.Def_FirstPassageLinearTransport_Constants
import Definitions.hex_39.hex_e2.Def_FirstPassageLinearTransport_FixedPolylogParameters
import Theorems.hex_4b.hex_74.Thm_FirstPassageLinearTransport_driftGap_pos
import Theorems.hex_0e.hex_9f.Thm_FirstPassageLinearTransport_logTwoThree_pos


set_option autoImplicit true
open FirstPassageLinearTransport
open Filter
open scoped Real Topology
noncomputable section
namespace FirstPassageLinearTransport
theorem _root_.solution :
    0 < firstPassageEndpointDisplacement := by
  unfold firstPassageEndpointDisplacement
  exact div_pos driftGap_pos logTwoThree_pos
end FirstPassageLinearTransport
