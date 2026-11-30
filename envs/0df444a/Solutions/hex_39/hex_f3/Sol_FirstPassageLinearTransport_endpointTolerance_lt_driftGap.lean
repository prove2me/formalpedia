-- Prove2me | solution 1 for FirstPassageLinearTransport.endpointTolerance_lt_driftGap
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-26T12:58:08.998894+00:00
-- url     : https://prove2.me/submissions/494c1cc5-0cad-4762-91ae-c60bc1807d44

import Definitions.hex_81.hex_43.Def_FirstPassageLinearTransport_AdjustableEntropyRate
import Definitions.hex_0e.hex_20.Def_FirstPassageLinearTransport_Constants
import Definitions.hex_39.hex_e2.Def_FirstPassageLinearTransport_FixedPolylogParameters
import Theorems.hex_ff.hex_2c.Thm_FirstPassageLinearTransport_endpointLambda_pos
import Theorems.hex_fb.hex_d0.Thm_FirstPassageLinearTransport_endpointLambda_lt_one
import Theorems.hex_4b.hex_74.Thm_FirstPassageLinearTransport_driftGap_pos


set_option autoImplicit true
open FirstPassageLinearTransport
open Filter
open scoped Real Topology
noncomputable section
namespace FirstPassageLinearTransport
theorem _root_.solution (n : ℕ) :
    endpointTolerance n < driftGap := by
  unfold endpointTolerance
  nlinarith [driftGap_pos, endpointLambda_pos n, endpointLambda_lt_one n]
end FirstPassageLinearTransport
